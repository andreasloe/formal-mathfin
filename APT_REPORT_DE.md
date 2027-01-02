# Ein Kovarianz-Bewertungsfaktor bei endlich vielen Wertpapieren

Wissenschaftlicher Bericht zum Arbeitsstand des Beitrags
`feat/apt-single-pricing-factor`, 2. Januar 2027

## 1. Ausgangsproblem und Voraussetzungen

In der klassischen Arbitrage Pricing Theory (APT) wird die stochastische Struktur der
Renditen durch ein Faktormodell vorgegeben. Die Frage ist, ob sich aus der Abwesenheit
von Arbitrage auch ohne ein solches Renditemodell eine ökonomisch interpretierbare
Bewertungsgleichung gewinnen lässt. Dabei interessiert uns nicht, wie viele Zufallsgrößen
die Renditen erzeugen, sondern wie viele Zufallsgrößen zur Bewertung ausreichen.

Wir betrachten einen einperiodigen, reibungslosen Markt auf einem Wahrscheinlichkeitsraum
`(Ω, P)`. Es gibt endlich viele Titel. Ihre Überschusszahlungen
$X_i=R_i-R_f$ seien quadratintegrierbar; Positionen dürfen auch negativ sein.
Die Finanzierung über die risikolose Anlage erlaubt es, eine Position in den
Überschusszahlungen ohne anfänglichen Kapitaleinsatz einzugehen. Eine Arbitrage
ist eine solche Position, deren Zahlung fast sicher nichtnegativ ist und mit
positiver Wahrscheinlichkeit von null abweicht. Die Voraussetzung der Arbitragefreiheit
ist also eine Aussage über sämtliche gehandelten Portfolios.

## 2. Die Bewertungsbeziehung

Mit $\mu_i=E_P[X_i]$ und $\Sigma_{ij}=\operatorname{Cov}_P(X_i,X_j)$
suchen wir eine Position $b$, für die $\Sigma b=\mu$ gilt. Setzt man
$G=\sum_j b_j X_j$, so folgt daraus $E_P[X_i]=\operatorname{Cov}_P(X_i,G)$.
Im Allgemeinen ist die Kovarianzmatrix nicht invertierbar. Der Satz wird deswegen
nicht über eine Inverse bewiesen.

Für jede Position $d$ gilt
$\operatorname{Var}_P(\sum_j d_jX_j)=d^\top\Sigma d$.
Bei positiver Semidefinitheit von $\Sigma$ verschwindet dieser Ausdruck genau
dann, wenn $\Sigma d=0$. Der Erwartungswert der Position ist $d^\top\mu$.
Damit ist die Bedingung, dass Portfolios mit Varianz null auch den Erwartungswert
null besitzen, mit der Orthogonalität von $\mu$ zum Kern von $\Sigma$ äquivalent.
Der Bildraum einer symmetrischen Matrix ist das orthogonale Komplement ihres
Kerns. Die gesuchte Position existiert folglich genau dann, wenn diese Bedingung
erfüllt ist. Dies ist der Inhalt von `exists_isPricingWeights_iff`.

Arbitragefreiheit impliziert die Bedingung: Eine quadratintegrierbare Zahlung mit
Varianz null ist fast sicher konstant. Wäre die Konstante von null verschieden,
könnte man durch Wahl des Vorzeichens eine Arbitrage erzeugen.
Umgekehrt reicht die Nullvarianzbedingung nicht aus, um Arbitrage auszuschließen.
Ein beliebiger quadratintegrierbarer Kovarianzfaktor existiert genau dann, wenn
auch ein gehandelter solcher Faktor existiert (`exists_covariance_pricing_iff`).

Die Gewichte sind modulo $\ker\Sigma$ eindeutig. Eine Differenz zweier
zulässiger Gewichtssysteme erzeugt eine Zahlung mit Varianz und Erwartungswert null.
Daher ist die Zahlung $G$ innerhalb des gehandelten linearen Raums fast sicher
eindeutig, nicht aber ein beliebiger Kovarianzfaktor außerhalb dieses Raums.
Konstanten sowie Kovarianz-orthogonale Zusätze verändern die Bewertung nicht.

Aus der Linearität der Kovarianz folgt zudem
$E_P[G]=\operatorname{Var}_P(G)$. Sobald mindestens eine erwartete
Überschusszahlung von null verschieden ist, ist diese Varianz strikt positiv.
Die Beta-Bewertung $E_P[X_i]=\beta_i E_P[G]$ mit
$\beta_i=\operatorname{Cov}_P(X_i,G)/\operatorname{Var}_P(G)$
ist dann unmittelbar ableitbar. `exists_pricingFactor_beta` verbindet die
Existenz, die Momentengleichheit, die strikte Positivität und die Beta-Gleichung.
Für Bruttorenditen wird der risikolose Bruttozins entsprechend addiert.

## 3. Beziehung zur klassischen APT

Sei nun ein exaktes Faktormodell
$R_i=a_i+\sum_{k=1}^K \beta_{ik}F_k$ gegeben, wobei die endlich vielen
Faktoren quadratintegrierbar sind. Für jedes Wertpapier genügt eine fast sichere
Darstellung. Die Quadratintegrierbarkeit der Renditen folgt aus der von
Konstanten und endlichen Linearkombinationen; sie muss nicht erneut postuliert werden.

Kovarianzbildung mit $G$ ergibt die Ross-Gleichung
$E[R_i]-R_f=\sum_k\beta_{ik}\lambda_k$, wobei
$\lambda_k=\operatorname{Cov}(F_k,G)$.
Unter dieser Wahl der Prämien ist die Mehrfaktorbewertung mit der
Kovarianzbewertung äquivalent. Die Anzahl $K$ der Renditefaktoren wird dadurch
nicht reduziert. Bei linear abhängigen Ladungsspalten können auch die Prämien
nicht eindeutig sein. Ross' ursprünglicher Satz bleibt erhalten; die gemeinsame
endliche lineare Dualität wird in `NoArbitrageDuality.lean` verwendet.

## 4. Verhältnis zum CAPM

Die allgemeine Existenz begründet die Identifikation des Bewertungsportfolios
mit dem Marktportfolio nicht. Ein Referenzportfolio $Z$ erfüllt bei
nichtverschwindenden Prämien die verallgemeinerte Wertpapiermarktlinie genau
dann, wenn es fast sicher ein von null verschiedenes Vielfaches des gehandelten
Faktors ist. Die algebraische Tangentialitätsbedingung bedeutet bei positiver
Referenzvarianz, dass eine (gegebenenfalls negative oder nullwertige) Skalierung
des Referenzportfolios die Bewertungsgleichung erfüllt. Sie ist keine alleinige
Aussage über Mean-Variance-Effizienz oder Kapitalmarktgleichgewicht.

Im CAPM werden erst durch optimale Mean-Variance-Positionen und Markträumung
die Position im Markt und die Bewertungsposition verknüpft. Bei aggregierter
Risikotoleranz $T$ ist die Faktorposition $T^{-1}w_M$. Zu unterscheiden ist die
nichtnormierte Gesamtposition $w_M$ von den auf eins normierten Marktgewichten.
Die Identifikation, nicht die bloße Existenz einer Beta-Beziehung, ist der
ökonomische Mehrgehalt des CAPM. Roll (1977) erläutert den Zusammenhang von
klassischer Effizienzinterpretation und Testbarkeit; die vorliegende
algebraische Aussage ist davon abzugrenzen.

## 5. Vorzeichenbehaftete und positive Diskontierungsfaktoren

Der Preis eines gehandelten Endwertes $Y$ kann als $E_P[D Y]$
geschrieben werden. Für $R_f\ne0$ fordert die risikolose Anlage
$E_P[D]=1/R_f$; für die Überschusszahlungen folgt $E_P[D X_i]=0$.
Wir beschränken uns auf quadratintegrierbare $D$, damit die auftretenden
Produkte integrierbar sind. Mit einem gehandelten Bewertungsfaktor ist
$K=(1+E_P[G]-G)/R_f$ ein solcher vorzeichenbehafteter Diskontierungsfaktor.
Umgekehrt liefert ein solcher $D$ mit $G=-R_f D$ eine Kovarianzbewertung,
sodass die Nullvarianzbedingung, die Existenz gehandelter Bewertungsgewichte
und die Existenz eines vorzeichenbehafteten SDF äquivalent sind
(`pricingFactor_equivalence`).

Arbitragefreiheit ist im Allgemeinen eine stärkere Bedingung. Für $R_f>0$
und die angegebenen Integrabilitätsvoraussetzungen ist sie äquivalent zur
Existenz eines fast sicher strikt positiven SDF. Bei messbaren Payoffs
verbindet `noArbitrage_equivalence` dies zudem mit einem äquivalenten
Zentrierungsmaß. Der Beweis greift auf den vorhandenen endlichdimensionalen
FTAP und dessen Dichtekonstruktion zurück. Positivität bedeutet hier strikt
positiv fast sicher; Nichtnegativität reicht nicht.

## 6. Orthogonalzerlegung und Varianzminimum

Für zwei SDF desselben Marktes besitzt das Residuum $H=D-K$ Erwartungswert
null und erfüllt $E[H X_i]=0$ für alle Titel. Da $K$ im Raum aus Konstanten
und gehandelten Überschusszahlungen liegt, folgt $\operatorname{Cov}(K,H)=0$.
Somit gilt $\operatorname{Var}(D)=\operatorname{Var}(K)+\operatorname{Var}(H)$.
Der gehandelte Kern ist der eindeutige (bis auf fast sichere Gleichheit)
Minimalvarianz-SDF. Er kann negativ sein, obwohl ein anderes $K+H$
strikt positiv ist. Die Existenz einer solchen positiven Erweiterung
charakterisiert Arbitragefreiheit (`excessArbitrageFree_iff_exists_pos_kernel_add`).
Diese Darstellung vermeidet eine zusätzliche allgemeine Hilbertraum-Abstraktion;
die Orthogonalität wird direkt über die Momente bewiesen.

## 7. Beispiele

- **Zwei Renditefaktoren, ein Bewertungsfaktor:** Zwei unabhängige faire
  Vorzeichen $F_1,F_2$ erzeugen $X_1=1/4+F_1$, $X_2=1/2+F_2$.
  Der gehandelte Faktor mit Gewichten $(1/4,1/2)$ bewertet beide.
  Das gleichgewichtete Referenzportfolio kann die Wertpapiermarktlinie nicht
  erfüllen: bei zwei Zuständen mit demselben Referenzpayoff hat der
  Bewertungsfaktor unterschiedliche Werte.
- **Singuläre Kovarianzmatrix:** Ergänzt man $X_3=X_1+X_2$, ergibt sich die
  Matrix mit Zeilen $(1,0,1)$, $(0,1,1)$, $(1,1,2)$. Die Richtung
  $(1,1,-1)$ liegt in ihrem Kern. Die Gewichte $(1/4,1/2,0)$ bewerten;
  die Gewichte sind nicht eindeutig, der erzeugte Faktor ist es.
  Die Ross-Prämien sind $1/4$ und $1/2$. Für die Bruttorenditen wurde
  $R_f=2$ gewählt, damit auch die dritte Bruttorendite positiv bleibt.
- **Bernoulli:** Bei $X=(0,1)$ erlaubt die Varianz $1/4$ einen Faktor mit
  Gewicht 2, obwohl $X$ selbst eine Arbitrage ist. Bei $R_f=1$ ergibt
  sich der nichtnegative, aber nicht strikt positive Kern $(2,0)$.
- **Dreizustandsmarkt:** $X=(-2,4,11)$ hat Erwartungswert $13/3$ und
  Varianz $254/9$. Das Gewicht $39/254$ liefert bei $R_f=1$ den Kern
  $K=(501,267,-6)/254$; $D=(96,15,12)/41$ ist strikt positiv.
  Das Residuum ist $(549/10414)(7,-13,6)$, hat Mittelwert null und
  ist orthogonal zu $X$. Die Varianzen sind $169/254$, $1514/1681$
  und $549^2/(3\cdot41^2\cdot254)$. Die Gleichheit der Summe und die
  explizite positive Erweiterung illustrieren den Minimalvarianzsatz.
- **CAPM:** Im vorhandenen Zwei-Investoren-Beispiel bei Risikotoleranzen
  $1/2$ und $1/6$ werden die Überschussrenditen $54/625$ und $21/625$
  und die Gesamtposition $(6/5,4/5)$ durch Markträumung konsistent.
  Die Bewertungsposition $(9/5,6/5)$ entspricht dem Dreifachen der
  normierten Marktgewichte.

Die Rechnungen sind unabhängig rational bzw. algebraisch geprüft. Der jeweilige
formale Prüfstatus wird im Worklog und im PR-Entwurf festgehalten; mathematische
Kontrolle ist nicht mit der Elaboration eines Lean-Beweises gleichzusetzen.

## 8. Architektur und Begutachtung

`PricingFactor` enthält die endliche Kovarianzbewertung und ihre
algebraischen Schnittstellen, `PricingFactorSDF` die Momentenbedingungen
und Minimalvarianz, `PricingFactorEquivalence` die beiden Äquivalenzketten
und die Wertpapiermarktlinie. `ArbitragePricingTheory` verknüpft dies
mit Ross; `CAPMEquilibrium` mit der Gleichgewichtsaussage und
`MarketPricingFactor` mit den bestehenden Markt- und SDF-Begriffen.

Die drei Gutachten über den Commit 9c8783f bewerteten wissenschaftlichen Gehalt,
technische Qualität und Architektur. Besonders wichtig waren die präzise
Unterscheidung zwischen allgemeinem und gehandeltem Faktor, der fehlende
Nachweis öffentlicher Anwendungswege, die redundant vorausgesetzte
Quadratintegrierbarkeit der Renditen, punktweise statt fast sicherer
Faktormodelle und wiederholte Momente bzw. Skalierungsbeweise.
Die Überarbeitung verwendet die bereits vorhandenen Kovarianzmatrix-, Nullvarianz-,
FTAP- und SDF-Sätze; zusätzliche Beispiele verwenden die öffentlichen Sätze
für echte Folgerungen. Drei erneute unabhängige read-only Reviews bestätigten
diese Richtung; insbesondere wurde das fehlende Kongruenzlemma in der
gepinnten Mathlib-Version festgestellt und die CAPM-Daten kontrolliert.

## 9. Verifikation und Abgrenzung

Aktueller lokaler Prüfstand (Lean 4.36.0): Der Build der drei Zielmodule
ArbitragePricingTheory, MarketPricingFactor und CAPMEquilibrium war mit
6.558 Jobs erfolgreich. Beide erweiterten Beispielquellen elaborierten
ohne Fehler mit ihren direkten Importen; dies ersetzt nicht den
Gesamtbuild mit dem Umbrella-Import. Zwölf gezielte Axiomenprüfungen
ergaben ausschließlich propext, Classical.choice und Quot.sound.
Der Ledger-Status ist 1.638 aktuell, 45 veraltet, 0 fehlend. Die
Integration des Upstream-Stands d3e38c603 ist inzwischen vorgenommen worden.
Die acht Konflikte betrafen überwiegend generierte oder gemeinsam gepflegte
Metadaten. Nach Übernahme der gültigen Nachweise sind 1.691 Korpuseinträge
aktuell, 57 veraltet und keiner fehlt. Die Metadaten und die erzeugte Liste
der Axiomenprüfungen sind aktuell; der Blueprint muss noch aus der integrierten
Lean-Umgebung exportiert werden.
Die historische erfolgreiche Build-, Lint- und Ledger-Verifikation der alten
Version ist nicht auf geänderten Quelltext übertragbar. Aktuelle Ergebnisse,
Axiomenprüfung, Blueprint und Ledger müssen auf der jeweiligen Revision
ausgewertet werden; siehe `APT_WORKLOG.md` und `PR_DRAFT.md`.
Auf der integrierten Revision `7464a52982` gelang die gezielte Kompilierung
von 6.560 Jobs. Zwölf Axiomenprüfungen lieferten erneut nur die drei
Standardaxiome. Beide Anwendungsquellen elaborierten mit ihren direkten
Importen. Im vorgeschriebenen Host-Testlauf bestanden 602 Tests;
fünf Tests, die eine kompilierte Lean-Umgebung benötigen, waren von diesem
Lauf ausgeschlossen. Ein Vergleich der kompilierten Typfingerabdrücke
zeigt, dass sich bei `ExactFactorNoArbitrage` nur das definierende Modul
ändert. Der ursprüngliche Modulimport macht die Definition weiterhin
öffentlich zugänglich. Die entsprechende API-Transition ist vorbereitet.
Der Gesamtbuild mit Blueprint-Export, Deklarationsindex und Lint (Run 34)
war auf dieser Revision erfolgreich. Der Vergleich der öffentlichen API
mit der Upstream-Revision sowie die Prüfung der kompilierten Anwendungen
waren ebenfalls erfolgreich. Die erneute Ledger-Verifikation (Run 29) war ebenfalls erfolgreich;
auf der geprüften Revision sind 1.748 Einträge aktuell, keiner veraltet
und keiner fehlt.

Die Architekturprüfung ergab zwei Abweichungen: Die Bedingung
`ZeroVarianceZeroPremium` war nicht als Existenzbedingung für die
Kovarianzbewertung klassifiziert. Außerdem wurden vier allgemeine
Aussagen über Erwartungswert, Kovarianz und Linearkombinationen im
Portfolio-Modul als finanzwirtschaftliche Sätze erfasst. Wir haben die
Klassifikation ergänzt und die vier Aussagen in das neue Modul
`Probability.Analysis.FiniteFamilyMoments` verschoben. Die Aussagen,
ihre Typfingerabdrücke und ihre Beweisabhängigkeiten sind unverändert.
Der lokale Build von 6.562 Jobs war erfolgreich. Kombiniert man den neu
kompilierten Index dieser vier Aussagen mit dem Deklarationsindex aus
Run 34, so ergibt sich für die Reichweitenkennzahl wieder der
zulässige Wert 181 Promille. Dies ist eine gezielte Nachprüfung; die
Architekturprüfung anhand eines neuen Gesamtindexes und die
Ledger-Verifikation der endgültigen Revision stehen noch aus. Der Vergleich
der Eingabe-Hashes zeigt, dass 46 der 57 neu geprüften Einträge durch die
Auslagerung betroffen sind. Elf Nachweise sind unverändert gültig. Der
Ledger weist nach Übernahme der Nachweise 1.702 aktuelle, 46 veraltete
und keine fehlenden Einträge aus.

Der Beitrag enthält keine Theorie unendlich vieler Wertpapiere, keine
empirische Faktoridentifikation, keine allgemeine Charakterisierung sämtlicher
Marktgleichgewichte oder eine eigenständige Theorie der Marktvollständigkeit.
Eine allgemeine Hilbertraumprojektion, die vollständige Charakterisierung
zulässiger Kovarianzfaktoren/Ross-Prämien und die direkte Maßkonstruktion
für einen gegebenen positiven SDF sind mögliche Folgearbeiten.
