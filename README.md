# Ivazildo — música + notícias (servidor MCP)

Serviço para o agente **Ivazildo** (Xiaozhi na ESP32-S3) deixar de ser limitado:

- **Tocar música específica** pelo nome/artista — do mundo todo, antiga ou atual.
- **Tocar música aleatória** — qualquer uma, por gênero, década, país, idioma ou clima.
- **Notícias atualizadas** do Brasil e do mundo, por tema (geral, esporte, futebol, **Corinthians**, política, economia, tecnologia, entretenimento).
- **Cotação** do dólar, euro e Bitcoin.
- **Clima** de qualquer cidade, **data/hora** e **busca de informação atual**.

## O que dá para pedir por voz

- “Ivazildo, toca Evidências, do Chitãozinho e Xororó.”
- “Toca uma música aleatória.” / “Surpreende aí.”
- “Toca uma música atual, deste ano.” / “Toca hits de 2026.”
- “Toca sertanejo atual.” / “Toca um modão antigo.” / “Toca forró.”
- “Toca anos 80.” / “Toca rock clássico.” / “Toca jazz.” / “Toca música latina.”
- “Quais são as notícias de hoje?” / “Notícias do Corinthians.”
- “Quanto está o dólar agora?” / “E o euro? E o Bitcoin?”
- “Como está o tempo em São Paulo?”

## Limite importante da música (direitos autorais)

Não existe um catálogo legal gratuito com **todas** as músicas famosas completas sob demanda — isso exige serviço licenciado/assinatura (Spotify, Deezer Premium etc.), e este projeto **não** baixa nem extrai música do YouTube/Spotify.

O que ele faz, nesta ordem:

1. **Arquivos próprios** na pasta `music/` (suas gravações/arquivos licenciados).
2. **Audius** e **Jamendo** (Jamendo só se você criar o `client_id` gratuito): catálogos de artistas independentes, música completa.
3. **Internet Archive**: coleções abertas/licenciadas e gravações antigas, música completa.
4. **Preview oficial de 30 segundos da Deezer**: quando a música famosa não está nos catálogos acima, ele toca só o trecho oficial e **avisa que são 30 segundos**.

Na prática: música independente, antiga de acervo aberto e arquivos seus tocam inteiras; hit comercial famoso muitas vezes vem só em preview de 30s. Rádio online pública (`play_radio`) é complemento: toca a programação ao vivo do estilo/época, não uma música escolhida.

## Como funciona

```
Placa ESP32-S3 ⇄ nuvem xiaozhi.me ⇄ (WebSocket wss, conexão de saída) ⇄ este serviço no Render
```

- O serviço **conecta de saída** no endpoint MCP do agente. Não precisa abrir porta nem ter IP fixo.
- O endereço com token (`wss://api.xiaozhi.me/mcp/?token=...`) fica **só** na variável de ambiente `MCP_ENDPOINT` do Render. Nunca no código, nunca no GitHub, nunca em foto/print.
- Quando uma tool de música é chamada, ela devolve texto + `ResourceLink` (`resource://read_from_http`, URL do áudio na descrição). O servidor Xiaozhi então pede o áudio em páginas de 100 KiB via `resources/read` (blob base64, marcador `[DONE]` no fim) e transmite para a placa. Esse é o formato usado por projetos de música do ecossistema Xiaozhi; **ainda precisa ser confirmado na nuvem oficial** com o teste da seção “Primeiro teste” abaixo.
- Notícias vêm de RSS públicos (BBC Brasil, CNN Brasil, Agência Brasil, Google Notícias por tema) sempre com **fonte e data/hora**. Cotação: AwesomeAPI. Clima: Open-Meteo.

## Passo a passo (só com o celular)

### 1. Subir o código para o GitHub

1. Baixe o zip `ivazildo-musica-mcp.zip` e descompacte no celular (ZArchiver).
2. No GitHub (github.com, logado), toque em **+ → New repository**.
3. Nome: `ivazildo-musica-mcp`. Pode deixar **Public** (não tem nenhum segredo no código) ou Private.
4. Toque em **Create repository**.
5. Na página do repositório vazio, toque em **uploading an existing file**.
6. Selecione **todos os arquivos** da pasta descompactada (`app.py`, `requirements.txt`, `render.yaml`, `README.md`, `ROLE_IVAZILDO.txt`, `.env.example`, `.gitignore` e as pastas `tests` e `music`) e confirme o commit.

> Nunca envie um arquivo `.env` com o token. O `.gitignore` já bloqueia isso.

### 2. Criar o serviço gratuito no Render

1. Entre em **render.com** e crie a conta com **Sign in with GitHub** (plano gratuito, sem cartão para web service free).
2. Toque em **New + → Blueprint** e escolha o repositório `ivazildo-musica-mcp`. O arquivo `render.yaml` já configura tudo (Python, plano free).
   - Se o Blueprint não aparecer: **New + → Web Service**, escolha o repositório, Runtime **Python**, Build Command `pip install -r requirements.txt`, Start Command `python app.py`, plano **Free**.
3. Antes de finalizar, o Render vai pedir a variável **`MCP_ENDPOINT`** (marcada como secreta). Deixe a tela aberta e pegue o valor no passo 3.

### 3. Pegar o endpoint no Xiaozhi e colar direto no Render

1. Abra **xiaozhi.me → Console → Ivazildo → Configure → Extensions**.
2. Expanda **Custom Services → MCP Endpoint**.
3. Toque no ícone de **copiar** ao lado do endereço `wss://api.xiaozhi.me/mcp/?token=...`.
   - Não tire foto dessa tela com o token visível e não cole o token em conversa nenhuma.
4. Volte ao Render, cole no campo **`MCP_ENDPOINT`** e confirme o deploy.
5. Aguarde o deploy terminar (alguns minutos). Nos **Logs** do Render deve aparecer `conectado ao Xiaozhi`.
6. Volte ao Console do Xiaozhi: **Endpoint Status** deve mudar para **Connected**. Se não mudar, veja “Problemas comuns”.

### 4. Colar o texto de comportamento (Role)

1. Abra o arquivo `ROLE_IVAZILDO.txt` deste projeto e copie tudo.
2. No Console: **Ivazildo → Configure → Role**, ative a personalização da descrição e cole o texto.
3. Toque em **Save**. Aperte **RESET** na placa uma vez.

Esse texto manda o Ivazildo usar as tools sempre que a pergunta envolver notícia, cotação, data atual ou música — e nunca mandar você visitar um site.

### 5. (Opcional) Jamendo — mais músicas completas

1. Crie conta gratuita em **developer.jamendo.com** e um aplicativo para obter o `client_id`.
2. No Render: serviço → **Environment** → adicione `JAMENDO_CLIENT_ID` com esse valor.
3. Salve; o Render redeploya sozinho. Sem isso, Audius + Internet Archive + preview já funcionam.

### 6. (Opcional) Suas músicas

Coloque MP3 que você tem direito de usar na pasta `music/` do repositório, nomeando `Artista - Nome da música.mp3`. Depois do redeploy, peça pelo nome.

## Primeiro teste (o que prova se o áudio toca na placa)

Com a placa no carregador, alto-falante plugado e o Render acordado (abra a URL do serviço no navegador uma vez), aperte **BOOT** e peça, um de cada vez:

1. “Quanto está o dólar agora?” → deve responder o valor com fonte/horário. **Prova tools + informação atual.**
2. “Quais são as notícias do Corinthians?” → deve resumir com fonte e data.
3. “Toca uma música aleatória atual.” → deve anunciar a música e **tocar no alto-falante**.

Nos **Logs** do Render, o caminho saudável é:

```
conectado ao Xiaozhi
MCP initialize
MCP tools/list
MCP tools/call tool=play_random_song
resources/read start=0 bytes=102400 done=False
resources/read start=102400 bytes=... 
resources/read ... done=True
```

- Se tocar: o retorno de áudio da nuvem oficial está confirmado. 🎉
- Se houver `tools/call` de música mas **nenhum** `resources/read`: a nuvem oficial não está buscando o áudio desse jeito para MCP personalizado. A música não vai tocar por esse caminho; notícias/cotação/clima continuam funcionando. Guarde o log (sem token) para investigar alternativa.
- Se houver `resources/read` mas não sair som: problema de formato/paginação — guarde o log e os primeiros `start/bytes`.

Para parar a música: aperte **BOOT** uma vez.

## Render gratuito dorme — saiba disso

O web service free do Render **dorme após ~15 minutos sem tráfego** e leva cerca de 1 minuto para acordar. Dormindo, ele desconecta do Xiaozhi e o primeiro pedido pode falhar ou demorar. Para acordar: abra a URL do serviço (`https://ivazildo-musica-mcp.onrender.com/`) no navegador, espere carregar, confira **Connected** no Console e peça de novo. Não é um serviço 24/7 gratuito; para uso contínuo seria preciso plano pago ou outro hospedeiro sempre ligado.

## Problemas comuns

- **Endpoint Status continua Not Connected**: confira se colou o endereço completo (começa com `wss://`), se o deploy terminou e se os logs mostram `conectando`/`conectado`. Se você expandir o MCP Endpoint de novo no Console, pode gerar endereço novo — recopie e atualize a variável no Render.
- **Ele responde sem usar a tool** (ex.: manda visitar site): confira se colou o `ROLE_IVAZILDO.txt`, salvou e apertou RESET. Peça de forma direta: “Pesquisa agora e me diz quanto está o dólar.”
- **Música famosa só toca 30 segundos**: é o preview oficial; limite de catálogo/direitos explicado acima.
- **Não achou a música**: tente nome + artista, ou peça aleatória do mesmo estilo / rádio do gênero.
- **Primeiro pedido do dia falha**: Render dormindo; acorde pela URL e repita.

## Segurança

- Token só em variável de ambiente. Se vazar (foto, commit, conversa), gere um endpoint novo no Console e atualize o Render.
- `resources/read` só lê URLs que uma tool acabou de gerar (registro temporário), para o serviço não virar proxy aberto.
- Logs nunca imprimem o endpoint/token.

## Desenvolvimento local (opcional)

```bash
pip install -r requirements.txt
python app.py --stdio        # MCP por stdin/stdout, para testar sem Xiaozhi
python -m pytest tests/      # protocolo, paginação de áudio, ranking, RSS
MCP_ENDPOINT='wss://...' python app.py
```

## Fontes e referências

- Documentação MCP do Xiaozhi: https://docs.xiaozhi.me/en/mcp/quickstart.html
- Formato de áudio `ResourceLink`/`resources/read` paginado: projeto comunitário `ABUGG-007/xiaozhi-mcp-music` e servidor Go `hackers365/xiaozhi-esp32-server-golang` (a confirmar na nuvem oficial pelo teste acima).
- Audius API: https://docs.audius.co · Jamendo API: https://developer.jamendo.com · Internet Archive: https://archive.org/developers · Deezer API (preview): https://developers.deezer.com
- Notícias RSS: BBC Brasil, CNN Brasil, Agência Brasil, Google Notícias · Cotação: AwesomeAPI · Clima: Open-Meteo · Rádios: Radio Browser + emissoras públicas verificadas em 15/12/2026.
