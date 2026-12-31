# aimathproofs

Demostraciones y contraejemplos para sucesiones de la [OEIS](https://oeis.org/). Cada ficha separa lo que prueba Lean de los argumentos en prosa, los cálculos independientes y los antecedentes públicos. Colección preparada con asistencia de IA.

[Resultados por tema](oeis/README.md) · [Catálogo CSV](oeis/catalogo.csv) · [Problemas para investigar](oeis/Pendientes.md) · [PDF](oeis/Demostraciones_OEIS.pdf) · [Fuente LaTeX](oeis/Demostraciones_OEIS.tex) · [English](#english)

## Por dónde empezar

- **Una conjetura con resultados parciales.** Para [A275972](oeis/Informe.md#a275972) están demostradas las dos comparaciones para [cinco partes](oeis/A275972/README.md) y [seis partes](oeis/A275972/Six/README.md) en todo total par positivo. El caso de seis partes confía en el compilador de Lean para un cálculo. La conjetura completa queda verificada hasta `n = 80`.
- **Una clasificación.** [A365658](oeis/Informe.md#a365658) determina todas las filas positivas. Son la 1, la 2 y los múltiplos de 4. La ficha distingue este teorema del contraejemplo de Aviv Orly en la fila 60.
- **Un contraejemplo.** [A081863](oeis/contraejemplos/binomiales/A081863.md) da el valor exacto en `n = 280`. El compuesto 561 pasa el criterio propuesto para detectar primos.
- **Una prueba con cálculo externo.** [A381927](oeis/Informe.md#a381927) tiene dos términos consecutivos iguales. Lean certifica los testigos y dos programas en Python descartan todos los candidatos menores.

El [informe](oeis/Informe.md) enlaza los 23 certificados y compara los enunciados con [Left to Solve](https://lefttosolve.com/). Por ejemplo, [A110073](oeis/Informe.md#a110073) explica cómo una búsqueda sin excepciones hasta mil millones convive con un contraejemplo mucho mayor.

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

[A275972](oeis/Informe.md#a275972) has Lean proofs of both comparisons for exactly [five](oeis/A275972/README.md) and [six](oeis/A275972/Six/README.md) parts at every positive even total. The six-part proof uses `native_decide` for one computation and therefore trusts the Lean compiler. The [larger sizes](oeis/A275972/SixPlus.md) remain partially resolved. Lean verifies the full sequence conjecture through 80.

Browse [results by topic](oeis/README.md), the [machine-readable catalog](oeis/catalogo.csv) or [research questions](oeis/Pendientes.md). This collection pairs OEIS proofs and counterexamples with Lean certificates and independent computations. It was prepared with AI assistance.

Start with [Wu’s second conjecture](oeis/contraejemplos/decimal/A090287_WuConjecture2.md). Put any positive number of copies of the same nonzero digit on both sides of **3638760318991**. The result is always composite. The first command above checks all 216 digit and length classes. The [Lean proof](oeis/contraejemplos/decimal/A090287_WuConjecture2.lean) covers every positive length.

The second command runs eight offline Python checks against the recorded outputs using Python 3.10 or newer. To check the Lean certificates, install Elan and Lake, then run `lake exe cache get` and `./oeis/verificar-lean.sh` from the repository root. The first run needs network access for the pinned dependencies.
