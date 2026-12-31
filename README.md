# aimathproofs

Demostraciones y contraejemplos para sucesiones de la [OEIS](https://oeis.org/). Cada ficha separa lo que prueba Lean de los argumentos en prosa, los cálculos independientes y los antecedentes públicos. Colección preparada con asistencia de IA.

[Resultados por tema](oeis/README.md) · [Catálogo CSV](oeis/catalogo.csv) · [Problemas para investigar](oeis/Pendientes.md) · [PDF](oeis/Demostraciones_OEIS.pdf) · [Fuente LaTeX](oeis/Demostraciones_OEIS.tex) · [English](#english)

## Por dónde empezar

- **Una conjetura con resultados parciales.** [Lean](oeis/A275972.lean) prueba las dos desigualdades de [A275972 para cinco partes](oeis/A275972/README.md) en todo total par positivo. Para [seis o más partes](oeis/A275972/SixPlus.md) compara los pares hasta 126 con el impar anterior y cubre una familia infinita cerca del mínimo. La conjetura completa queda verificada hasta `n = 80`.
- **Una clasificación.** [A365658](oeis/Informe.md#a365658) determina todas las filas positivas. Son la 1, la 2 y los múltiplos de 4. La ficha distingue este teorema del contraejemplo de Aviv Orly en la fila 60.
- **Un contraejemplo.** [A081863](oeis/contraejemplos/binomiales/A081863.md) da el valor exacto en `n = 280`. El compuesto 561 pasa el criterio propuesto para detectar primos.
- **Una prueba con cálculo externo.** [A381927](oeis/Informe.md#a381927) tiene dos términos consecutivos iguales. Lean certifica los testigos y dos programas en Python descartan todos los candidatos menores.

El [informe](oeis/Informe.md) enlaza los 22 certificados y compara los enunciados con [Left to Solve](https://lefttosolve.com/). Por ejemplo, [A110073](oeis/Informe.md#a110073) explica cómo una búsqueda sin excepciones hasta mil millones convive con un contraejemplo mucho mayor.

## Un contraejemplo en 216 casos

Toma el número **3638760318991**. Elige una cifra del 1 al 9 y escríbela el mismo número de veces a ambos lados. ¿Puede salir un primo? Para este número, el resultado siempre es compuesto. Los residuos se repiten cada 24 longitudes, así que basta comprobar 9 × 24 casos. La [demostración para A090287](oeis/contraejemplos/decimal/A090287_WuConjecture2.md) explica por qué.

Desde la raíz del repositorio, con Python 3.10 o posterior, ejecuta el ejemplo sin instalar paquetes.

```sh
python3 -I oeis/contraejemplos/decimal/verify.py
```

La salida esperada es `216 cases; gcd range 2..7950503`. Para repetir las ocho comprobaciones de Python y compararlas con el [registro publicado](oeis/verificacion/calculos.txt), ejecuta el siguiente comando sin conexión.

```sh
python3 tests/test_oeis.py -v
```

Los [certificados Lean](oeis/README.md#lean) se comprueban por separado. El [informe](oeis/Informe.md) distingue los resultados formalizados de los cálculos finitos y las hipótesis pendientes.

## English

[A275972](oeis/A275972/README.md) proves both five-part comparisons for every positive even total in [Lean](oeis/A275972.lean). It adapts [@mjkang-estrella’s proof](https://github.com/lefttosolve2/open-math-agents/blob/bc6001abb27fedf2fcebe339a33b5b481c1254d2/proofs/oeis-a275972.R1.H3.R1.H1.lean) with a tighter error bound. For [six or more parts](oeis/A275972/SixPlus.md), Lean compares even totals through 126 with the preceding odd total. For every fixed size $j\ge7$ the comparison holds through $2^j+10$. Lean also verifies the unrestricted conjecture through 80.

Browse [results by topic](oeis/README.md), the [machine-readable catalog](oeis/catalogo.csv) or [research questions](oeis/Pendientes.md). This collection pairs OEIS proofs and counterexamples with Lean certificates and independent computations. It was prepared with AI assistance.

Start with [Wu’s second conjecture](oeis/contraejemplos/decimal/A090287_WuConjecture2.md). Put any positive number of copies of the same nonzero digit on both sides of **3638760318991**. The result is always composite. The first command above checks all 216 digit and length classes. The [Lean proof](oeis/contraejemplos/decimal/A090287_WuConjecture2.lean) covers every positive length.

The second command runs eight offline Python checks against the recorded outputs using Python 3.10 or newer. To check the Lean certificates, install Elan and Lake, then run `lake exe cache get` and `./oeis/verificar-lean.sh` from the repository root. The first run needs network access for the pinned dependencies.
