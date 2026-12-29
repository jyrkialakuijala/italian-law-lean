# Findings in the text of the law

Collected from the modules by `scripts/module_table.py`; do not edit here. A finding is a
consequence of the text as read in the module: a gap, a cliff, a conflict or a dead reference. No
jurist has reviewed them, and courts may already have settled some. Wrong citations between acts are in
`results/citations.tsv`.

## [Civil/Breach](ItalianLaw/Civil/Breach.lean)

- on the reading of `exclusionVoid` a debtor cannot exclude his liability for his own gross fault, but can for the intentional acts of those he sends to perform in his place, unless a rule of public policy is broken. Delegating the performance makes the clause valid.
- under artt. 1467 and 1468 the party struck by hardship can ask for exactly one remedy, and it is the opposite one in the two kinds of contract. In an exchange he can only ask to end the contract; to keep it on fair terms he depends on an offer of the other party, who may prefer to let it end.

## [Civil/Brokerage](ItalianLaw/Civil/Brokerage.lean)

- the general rules alone give the wrong answer for mediators under L. 39/1989: a firm deal made by the work of an unregistered agent earns the commission by art. 1755 of the Civil Code, and none by art. 6 of the special law, which art. 1765 saves.
- where the parties fixed no commission, the two laws send to different deciders. By art. 1755 of the Civil Code the court decides in the end; for an estate agent art. 6 of L. 39/1989 names not the court but the board of the chamber, whose decision comes before usages.

## [Civil/CashPayments](ItalianLaw/Civil/CashPayments.lean)

- the figure of 3 000 euros in the first sentence of art. 49 governs no ordinary transfer since July 2020: the limit is in paragraph 3-bis.
- a violation of December 2021 notified in January 2022 falls into neither period, if both days have to lie in it (the reading adopted in `fineRange`), and gets the old minimum of 3 000 euros, more than both an earlier and a later one. The rule on the more favourable law does not help: it is for older violations. [DLGS:2007:231 art. 69] «Per le violazioni commesse anteriormente all'entrata in vigore del decreto legislativo 25 maggio 2017, n. 90»
- since the ordinary minimum fell to 1 000 euros in 2022, the minimum meant for lesser gravity is higher than the ordinary one for every cheque above 10 000 euros (here for whole euros), up to 30 000. The text does not say that the lower one is taken; it only opens by leaving paragraph 1 untouched. [DLGS:2007:231 art. 63] «Fermo quanto previsto dal comma 1»

## [Civil/Claims](ItalianLaw/Civil/Claims.lean)

- naming the debtor does not save a sale in bulk of future claims beyond 24 months, and the limit does not touch the same claims sold one by one, for which the article sets no time.
- silence in the contract has opposite effects. By the Civil Code the seller of claims does not answer for the solvency of the debtor; if the buyer is a factor under L. 52/1991 he answers up to the whole price.
- the way in which a third person takes on the debt decides which defences he has if the contract is silent. In an *accollo* he can raise the defences founded on his contract with the old debtor, and in the two other ways he cannot (a delegate can if the relation of debtor and creditor is void). Who took on the debt unasked can instead raise the defences of the old debtor, except set-off and those that are personal or arose later; a delegate cannot raise them without an express reference.

## [Civil/Condominium](ItalianLaw/Civil/Condominium.lean)

- with four owners or fewer, four fifths of the owners are all of them: the use of common parts can then be changed only by everybody, although art. 1117-ter asks for four fifths only. From five owners on one can be outvoted.
- on second call a meeting can be validly held and yet have to be unanimous by value: when just a third of the value is present, no ordinary proposal passes against anybody who holds value.
- art. 1137 lets who abstained challenge resolutions contrary to the law or the regulation, but art. 1107, to which art. 1138 sends the regulation, names only those against and those absent. Whether art. 1137 stays open beside it for the resolution that approves the regulation, the text does not say. Art. 66 of the implementing provisions, on defects of the call, does not name who abstained either (`annullableForCall`).
- of art. 1118 only the ban on renouncing common parts is protected against the regulation. The right to leave the central heating, in its fourth paragraph, and the costs of art. 1123 are not on the list.

## [Civil/Contract](ItalianLaw/Civil/Contract.lean)

- for natural incapacity the five years run from the contract although the person is still incapable, and the grounds of suspension of art. 2942 name only minors and the interdicted. Whoever recovers after more than five years finds the action barred before he could bring it; if he had been under interdiction until the same day he would have five more years. Sued for performance, he can still plead the defect (art. 1442, last paragraph; `Defect.pleaSurvives`).
- artt. 1382 and 1229 overlap. A penalty below the real damage has by art. 1382 the effect of limiting the damages, and art. 1229 makes void any pact that limits liability for intent or gross fault in advance; neither article mentions the other. The overlap arises exactly when no further damage was agreed, the fault is at least gross, and the damage exceeds the penalty.
- the power to reduce an excessive sum is given in art. 1384 for the *penale* alone; artt. 1385 and 1386 have none. For the same excessive sum the court can bring a penalty down to what is fair, and for a deposit these articles give it no such power.

## [Civil/Deposit](ItalianLaw/Civil/Deposit.lean)

- art. 1786 extends these rules to places that let no lodging, such as restaurants, baths and theatres, but the limit of art. 1783 is measured only by the price of the lodging for a day, and the time in which a thing counts as brought by the time in which the client has the lodging. For a thing taken as brought there, lost without fault and without custody, the section makes the keeper liable and does not say up to what amount.

## [Civil/FairPay](ItalianLaw/Civil/FairPay.lean)

- where the relation with an enterprise outlasts the work, the two limitations of one engagement start on different days. The claim of the client starts when the work is done, that of the professional only when the relation ends.

## [Civil/FarmLeases](ItalianLaw/Civil/FarmLeases.lean)

- by the general rule an oral lease of land for fifteen years, the least length of a farm lease, is void; by art. 41 it is valid for farm land, and binds third parties though not registered. The list of art. 1350 does not mention this exception.
- a lease that nobody ends in time does not go on for its own length with a farmer: five years, agreed with assistance, become fifteen more, and so do twenty. With another tenant twenty years are followed by twenty; what follows five is open. The parties can agree otherwise with assistance.
- art. 4-bis lets the tenant step in only against a lease made within six months of the expiry. A landlord who told nobody of the offers and lets the land a day later keeps the new tenant. Whether he owes damages for not having told offers that he had at the expiry the article does not say.
- the ban on subleases does not free the land at once. A landlord who acts in March 2026 against a lease that runs to 2035 may have the subtenant until November 2029.

## [Civil/FarmPreemption](ItalianLaw/Civil/FarmPreemption.lean)

- a professional farmer who owns the land next door can buy before others; one who for years has held and farmed the very land that is sold cannot. L. 154/2016 added him to the neighbours of art. 7 only, art. 8 speaks of land let to *coltivatori diretti*, and art. 7 of L. 203/1982 equates the two [L:1982:203 art. 7] «ai fini della presente legge», which is on leases.

## [Civil/Insurance](ItalianLaw/Civil/Insurance.lean)

- an insurer who learns of the truth and lets the three months pass in silence owes the whole sum to a policyholder who had acted with intent or gross fault, because he has lost the challenge, but only the reduced sum to one without such fault: the words of art. 1893 end the reduction with his declaration of withdrawal, not with the end of the time for it (see the reading adopted in `Misstatement.due`; under the other one both get the whole sum).
- the first sentence looks at the intent of the insured, the second at that of the policyholder. When they are one person exactly one sentence applies. When they are two and only the insured acted with intent, the contract is both not valid and effective up to the real value; when only the policyholder did, neither sentence applies.
- the right of the insured to leave a contract of more than five years after the fifth is in the first paragraph of art. 1899, where the law that wrote it put it: [L:2009:99 art. 21] «Al primo comma dell'articolo 1899 del codice civile, il secondo periodo e' sostituito dai seguenti»; and art. 1932 protects only the second, that on tacit extension. So the list does not say that a clause excluding that right is replaced. Nor does it name the three days for the notice of a loss (art. 1913).

## [Civil/Interest](ItalianLaw/Civil/Interest.lean)

- the decree with the rate for 2025 was published on 16 December 2024, one day after the last day the code allows; it is the only late one of the twenty-one. By the letter of the article the rate for 2025 stays at 2,5 per cent instead of 2. (15 December 2024 was a Sunday. The code has no extension for this time limit, which is not one of limitation; if the last sentence, which speaks of a rate being fixed and not of its publication, looks at the day of issue, 10 December, the decree is in time.)
- art. 1224 compares the two rates but does not foresee that the legal rate changes. In the reading of `defaultRate`, a creditor whose rate was above the legal one at default gets less than a creditor who had agreed nothing, as soon as the legal rate passes the agreed one; the two readings differ exactly then.
- an agreement on the rate, even one above the legal rate, takes away the higher rate of the fourth paragraph. Once in court, the creditor who had agreed `r` is worse off than one who had agreed nothing whenever `r` is less than eight points above the reference rate.
- letters b and d do not say which goes first when the date of the invoice is uncertain and an acceptance is due. By letter b, which has no exception for it, the term runs from the goods, and the thirty days can be over before the debtor has accepted them. Letter d would need proof that the invoice came no later than the acceptance; if there is such proof although the exact day is unknown, both letters fit.

## [Civil/Leases](ItalianLaw/Civil/Leases.lean)

- silence has opposite effects. If neither party writes, the lease is renewed; if one proposes new conditions and the other is silent, it ends, although the proposer may have wanted only a different rent.
- *in the wording only:* the text in force of art. 27 does not print the numbers 1) and 2) to which art. 34 refers. They are read here as the activities of its first paragraph.
- a hotel is bound for longer but gets less in proportion. At a constant rent the compensation is a quarter of the rent of one least term for a business (18 months of 72), and less than a fifth for a hotel (21 of 108).
- co-tenants have half the time of a single tenant. One who first speaks up between the 31st and the 60th day is in time by the second rule and has renounced by the other.
- the two laws take opposite techniques. For a dwelling the compensation has a floor and no ceiling, for a business a ceiling and no floor.
- one year more frees the index. A shop let for six years cannot follow the whole index, one let for seven can.
- a lease of the ordinary least duration for urban property does not meet the limit of art. 1606. A dwelling at a freely agreed rent is let for four years at least and a shop for six, both more than three: only another provision of law, which the article reserves, can keep them. A dwelling let on local terms, for three years, is within it.

## [Civil/Limitation](ItalianLaw/Civil/Limitation.lean)

- a quick end of the criminal case takes time away from the victim. The claim is barred earlier than if nobody had been tried whenever the end comes before the difference between the two periods: with a crime of six years on the road (72 months against 24), any final judgment in the first four years.
- the printed list of art. 2941 is not the law in force: five relations suspend limitation without standing in it, four by judgments of the Constitutional Court and one by a law that did not amend the article.
- in bad faith a car is acquired in ten years and a bicycle in twenty: the second paragraph of art. 1162 has one period for whoever lacks a condition of the first, good faith included, while art. 1161 doubles the time for bad faith.

## [Civil/Loan](ItalianLaw/Civil/Loan.lean)

- the amendment of 2011 is not a relaxation for all, nor a tightening for all. Below an average of 16 per cent the new limit is higher than the old one, above it lower; at 16 per cent both are 24.
- the two sanctions differ. An oral rate above the legal one falls to the legal rate, a usurious one to zero: with a legal rate above zero, the lender who agreed usury is worse off than one who agreed nothing or did not write.

## [Civil/RealEstate](ItalianLaw/Civil/RealEstate.lean)

- *in the wording only:* for its own deeds art. 40 refers for this to an article since repealed. [L:1985:47 art. 40] «Si applica in ogni caso il disposto del terzo comma dell'articolo 17» [L:1985:47 art. 17] «ARTICOLO ABROGATO DAL D.P.R. 6 GIUGNO 2001, N. 380»
- paragraph 1-bis names three elements after the words on nullity, and the remedy of paragraph 1-ter only two. Either a deed without the cadastral identification is void and no confirmation is provided for it, as in `CadastralDeed.void`, or the identification is not under the nullity; the text does not say which.
- a private writing without authentication is outside this nullity, which names only public deeds and authenticated writings, while the nullities for want of a planning certificate or of the permit reach deeds in either form: [DPR:2001:380 art. 46] «sia in forma pubblica, sia in forma privata».
- an easement on an existing building needs no mention of the permit, but is void without the cadastral statements, since art. 29 excludes only rights of guarantee.
- for a permit requested between the two dates it depends on the reading whether a sale without the insurance policy is void.
- a contract on building rights (number 2-bis of art. 2643) must be registered, but its preliminary is not among those that art. 2645-bis names, so that the promise cannot be given priority in this way.

## [Civil/RealRights](ItalianLaw/Civil/RealRights.lean)

- *in the wording only:* art. 957 still names art. 962, of which only [RD:1942:262 art. 962] «ARTICOLO ABROGATO» is left. The pre-emption of the grantor is gone too: [RD:1942:262 art. 966] «ARTICOLO ABROGATO».
- the Code still prints a sum that the later law has replaced. Fifteen times the rent is never the rent capitalised at a rate in whole hundredths of a percent; it would take a legal interest of 6.666… %. The later law names only the first three paragraphs of art. 971 when it repeals, [L:1970:1138 art. 10] «Sono abrogati l'articolo 966 ed il primo, secondo e terzo comma dell'articolo 971», so the paragraph on the sum was left in print. It is no open conflict: the fifteen rents hold [L:1970:1138 art. 9] «in ogni caso», and [L:1970:1138 art. 13] «Sono abrogate tutte le disposizioni incompatibili con la presente legge.»

## [Civil/Representation](ItalianLaw/Civil/Representation.lean)

- the power of attorney follows two rules of form. For a contract that is free in form but was written, an oral power has effect for an agent who signs in the name of the principal (art. 1392: only the forms prescribed count), and none for a party who later names the same principal (art. 1403: the form used counts, even if not prescribed).

## [Civil/Sale](ItalianLaw/Civil/Sale.lean)

- a hidden defect found after the year from delivery gives the buyer no action: it has ended before he could know of the defect, even if the seller concealed it. The general rule lets limitation run only from the day the right can be used (art. 2935); here the words *in ogni caso*, quoted at `Course.actionEnds`, set it aside. Only a suspension for fraud (art. 2941, number 8) can help.
- the second paragraph of art. 1495 frees the buyer from giving notice when the seller concealed the defect, but the third grants the plea only if notice was given, and does not repeat the exception. By the letter of the third, which is the reading of `Course.mayPlead`, the buyer who relied on the exemption keeps his action for the year and never has the plea; the article does not say which goes first.
- these articles let the buyer withdraw when he gets too much land, never when he gets too little, however much is missing: then they give him at most the reduction of the price.
- the two articles word the line of one twentieth differently: [RD:1942:262 art. 1537] «oltrepassi la ventesima parte» and [RD:1942:262 art. 1538] «superiore di un ventesimo». In the reading of `Measure.offByTwentieth`, with an excess of exactly one twentieth the buyer by body may withdraw, the buyer by measure may not; elsewhere they agree.

## [Civil/Security](ItalianLaw/Civil/Security.lean)

- custody by both parties is a way to constitute the pledge (art. 2786), but the article on the preference (art. 2787) names only the creditor and the third person. To the letter, such a pledge is constituted and its preference is not provided for, unless custody with the grantor counts as possession of the creditor, which the articles do not say.

## [Civil/Servitudes](ItalianLaw/Civil/Servitudes.lean)

- past nine years the price doubles at once. For ten years as much is due as for ever, for nine only half, with the duty to put the land back as it was (art. 1039). Art. 1038 has no scale by time.

## [Civil/Tort](ItalianLaw/Civil/Tort.lean)

- art. 2048 still applies the rule to the *affiliante* (foster parent by *affiliazione*). The institution is gone: [L:1983:184 art. 77] «Gli articoli da 404 a 413 del codice civile sono abrogati.» The words are left without a subject, but for affiliations granted before 1983.
- the same slight fault can cost more when it is a tort than when it is a breach of contract: the list in art. 2056 leaves out art. 1225, so that no rule limits the damages to foreseeable loss. The two measures agree for every loss only if the breach was intentional. In medical liability both stand side by side for one treatment: [L:2017:24 art. 7] «risponde, ai sensi degli articoli 1218 e 1228 del codice civile» the institution, «risponde del proprio operato ai sensi dell'articolo 2043 del codice civile, salvo che abbia agito nell'adempimento di obbligazione contrattuale assunta con il paziente» the doctor.

## [Civil/Works](ItalianLaw/Civil/Works.lean)

- the letter of art. 2226 does not repeat the exemption from notice of art. 1667. A client who gave no notice of a hidden defect loses the action against a self-employed worker even if the worker acknowledged or concealed the defect, while against a contractor he keeps it.

## [Family/CohabitationContracts](ItalianLaw/Family/CohabitationContracts.lean)

- the reference to the population register is to the wrong article. The contract is to be entered [L:2016:76 art. 1] «ai sensi degli articoli 5 e 7 del regolamento», but art. 5 is about people who live together for religion, care, military service or punishment. A couple is a family under art. 4, to which paragraph 37 of the same law refers correctly.
- the end of the suspension is written for criminal proceedings only. Those for interdiction do not end with a *sentenza di proscioglimento*; when they are over, the first words of paragraph 58 say that the effects return and the last that they wait for a judgment which cannot come.
- by the letter the contract does not end with the cohabitation. Paragraph 59 does not name that case, so that a couple who part stay bound, community of goods included, until one of them withdraws in due form, marries or dies.

## [Family/ForcedHeirship](ItalianLaw/Family/ForcedHeirship.lean)

- the birth of a first child can enlarge the disposable share. A testator with a spouse and a living parent may dispose of 1/4; with a spouse, a parent and one child, of 1/3, because the child excludes the parent. It drops back to 1/4 with the second child.
- the margin is zero in one group of families, a spouse with ascendants and siblings (other than two parents with one half-sibling). There the ascendants inherit exactly their reserve, so that after any gift in life their share of what is left falls short of it. Before the gift is reduced, art. 553 makes up the reserve from the shares of the siblings, who have none.
- the transitional rule forgets one day. It speaks of successions opened after the date of entry into force and of those opened before it; a person who died on 18 December 2025 itself falls under neither sentence, whatever was served and whenever one looks.
- under the reformed text goods that came from a gift are safer to buy than goods inherited under a will. The buyer from a donee is protected whenever the buyer from an heir or legatee is, and also against a claim registered in the first three years, when the latter is not.

## [Family/IntestateSuccession](ItalianLaw/Family/IntestateSuccession.lean)

- *in the wording only:* the text in force names the descendants of children twice. Two amendments of 2012 and 2013 replaced overlapping words of the older sentence.
- beside a spouse, ascendants and siblings are to share the remaining third [RD:1942:262 art. 582] «secondo le disposizioni dell'articolo 571», but the guaranteed quarter overrides those proportions in every case except one: two parents and a single half-sibling, where the ascendants get 4/15. In all other families the siblings together get exactly 1/12.
- representation has no limit of degree while the call of other relatives ends at the sixth. A descendant of a brother or sister any number of generations down, `2 + n` degrees away and for `n ≥ 5` not recognized as kin by art. 77, takes everything and excludes an uncle in the third degree.
- artt. 521 and 522 can be read so that they disagree. They agree if only the other children are held to concur with the renouncer, or if a child counts as alone when no other child is there; neither is said. Otherwise, with a spouse and one child of three renouncing, the spouse has 1/3 if the renouncer is taken never to have been called, and 3/7 if the vacant share accrues to all who concur. With an only child renouncing while a parent of the deceased lives, the spouse has 2/3 under the first rule, the parent coming in for the rest, and everything under the second. With two children the rules agree.
- art. 567 does not fit art. 74 as rewritten in 2012. A child adopted as a minor is a relative of the adopter's family, whom art. 572 calls to the succession, and at the same time a stranger to it under art. 567. The rules agree for adults only. No provision says which of the two gives way for minors; whoever lists the relatives in a `Family` must choose.

## [Family/Marriage](ItalianLaw/Family/Marriage.lean)

- art. 117 refers to the fourth paragraph of art. 87 and forgets the fifth. Marriage with a parent or child of one's former spouse whose marriage was annulled could have been authorized just as well, yet it stays open to challenge for ever, while uncle and niece are safe after a year.
- the law of 2016 bars a civil union with the killer of a civil partner and leaves open whether the same person may marry the survivor. Art. 88 was not amended, as artt. 86 and 124 were, and the text decides neither way (`homicideBars`).
- a dead reference. Artt. 1 and 2 of the divorce law still ask for the attempt at conciliation of art. 4, [L:1970:898 art. 4] «ARTICOLO ABROGATO DAL D.LGS. 10 OTTOBRE 2022, N. 149, COME MODIFICATO DALLA L. 29 DICEMBRE 2022, N. 197». By the letter no divorce begun since could be granted by a court. The attempt that the judge makes today rests on another provision, [RD:1940:1443 art. 473-bis.21] «ne tenta la conciliazione», which artt. 1 and 2 do not name.
- a dead reference. [RD:1942:262 art. 233] «ARTICOLO ABROGATO DAL D.LGS. 28 DICEMBRE 2013, N. 154». Denial of paternity is now in art. 243-bis, which art. 122 does not name. By its letter this ground of nullity can no longer be met when the child is born, whatever has been proved about paternity.
- for a debt of the community that the richer spouse did not contract in person, the limit of one half makes the creditor bear the poverty of the other, however rich that spouse is. If one spouse has nothing, common goods below half of the credit leave the creditor unpaid, and the result does not change with the wealth of the other.
- for civil unions paragraph 25 calls up only the second paragraph of art. 9, while the general clause of paragraph 20 would bring in the third as well. When the deceased has formed a new union, a divorced spouse shares the pension with the survivor; whether a former civil partner in the same position does, the two paragraphs leave undecided.

## [Family/Parenthood](ItalianLaw/Family/Parenthood.lean)

- the exemption rests on a separation that lasts longer than three hundred days, and [L:1970:898 art. 3] «sei mesi nel caso di separazione consensuale» no longer do. Spouses heard and separated by consent on 2 March 2026 may ask for divorce from 2 September. Divorced on 1 October, the woman may marry the next day without waiting, and a child born on 20 December has two presumed fathers. The twelve months of a contested separation still exclude it.
- the five years do not reach the third paragraph. The husband who was away, or who did not hear of the birth, has a year from his return or from the news however many years have passed: the limit does not depend on the day of birth at all. A husband who hears after ten years of the birth may deny the child; one who hears after ten years of the adultery may not.
- in years the two age limits of art. 291 do nothing. The article is about the adoption of adults ([RD:1942:262 art. 74] «adozione di persone maggiori di eta', di cui agli articoli 291 e seguenti»): who is at least 18 years older than somebody of at least 18 is at least 36, so neither the 35 years nor the exceptional 30 can ever decide a case. They bite only where a court shortens the difference.
- art. 351 still exempts the princes of the Royal Family. The only exemption that may not be waived is the one that nobody can hold since 1948.

## [Family/PropertyRegime](ItalianLaw/Family/PropertyRegime.lean)

- the rule and its exception fall together. Arts. 187 and 188 say that the common goods do not answer for debts from before the marriage or on unshared gifts, except as art. 189 says, and the exception gives these creditors exactly what every other creditor of one spouse has. (Art. 211 adds something only for goods which the debtor brought into the community by agreement.)

## [Family/SeparationAgreements](ItalianLaw/Family/SeparationAgreements.lean)

- the fine, lowest and highest, in cents, has lost its object. It is set for [DL:2014:132 art. 6] «All'avvocato che viola l'obbligo di cui al comma 3, terzo periodo, e' applicata la sanzione amministrativa pecuniaria da euro 2.000 ad euro 10.000.» In the text in force the third sentence of paragraph 3 begins with [DL:2014:132 art. 6] «Nell'accordo si da' atto»; the duty to send the copy to the registrar, for which the fine is imposed by the municipality that makes the entry, is the fourth. By the letter a lawyer who does not send it is not fined.

## [Criminal/Drugs](ItalianLaw/Criminal/Drugs.lean)

- the official consolidated text of art. 73 is not the law in force. Its paragraphs 1 to 4 are those of 2006, which the Constitutional Court struck down (judgment 32/2014); the text of 1990 applies again, and the note sends the reader to an older version of the page. [DPR:1990:309 art. 73] «una volta dichiarata l'illegittimita' costituzionale delle disposizioni impugnate riprende applicazione l'art. 73 del d.P.R. n. 309 del 1990 nel testo anteriore alle modifiche con queste apportate». That older text is not in the source used here.
- art. 75 does not name growing. By the text alone, someone who grows a plant for personal use commits a crime (if growing is in the revived text of art. 73 as it is in the printed one), and someone who buys or imports the same amount for the same purpose does not.
- large quantity together with adulteration fixes the penalty at thirty years: one number for all cases, the same that art. 64 c.p. sets as the utmost for any increase, and the court cannot graduate it unless mitigating circumstances come in.
- for the leader of an armed association the minimum of art. 74 meets the general maximum of art. 23 c.p.: the range is the single value of 24 years, unless another circumstance opens the way to the thirty of art. 64.
- mere membership (but for associations of paragraph 6) lapses after 48 years, double the term for intentional murder, and as an offence of art. 51, paragraph 3-bis, c.p.p. it has no ceiling once interrupted. [DPR:1988:447 art. 51] «per i delitti previsti dall'articolo 74 del testo unico approvato con decreto del Presidente della Repubblica 9 ottobre 1990, n. 309»

## [Criminal/Extinction](ItalianLaw/Criminal/Extinction.lean)

- reiterated recidivism counts twice. Take the form of two thirds, alone among the circumstances with special effect, and a term above the floor of six years. As a circumstance with special effect it lengthens the term itself (art. 157, second paragraph), and the lengthened term is then extended by two thirds for interruptions (art. 161). The two add up to 25/9 of the statutory maximum, where a person without a record has 5/4. (`9 * k` days: a maximum that divides evenly.)
- only the crimes *aggravated* by the mafia method have a total limit on extensions; for mafia association itself, terrorism, sexual violence and drug association the statute allows one after the other without end, so for them art. 344-bis guarantees no last day.

## [Criminal/ForbiddenAgreements](ItalianLaw/Criminal/ForbiddenAgreements.lean)

- a paid mediation is outside this article, however improper, if nobody pays the official and the act asked for is not itself a crime; and so is one that rests on relations merely boasted of.

## [Criminal/Liability](ItalianLaw/Criminal/Liability.lean)

- the scale of the law turns round: habitual drunkenness (art. 94) raises the penalty, while chronic intoxication (art. 95), where it excludes or greatly reduces the capacity, excludes or lowers it.
- the fourth paragraph (which says "always") does not repeat the condition of the first that the defender was forced by necessity. Read to the letter it justifies, whatever its "cases" are, an act against a violent intrusion that nothing made necessary; or "state of legitimate defence" refers back to the first paragraph, and then the fourth adds little. The text does not settle it.
- in a group of five or more nobody can have the mitigation for a contribution of minimal importance, since art. 114 excludes all cases of art. 112 and no. 1 of that article is a mere head count. The fifth person takes the benefit from the other four, whatever each of them did (unless the law of the single offence disposes otherwise, as no. 1 itself allows).

## [Criminal/Offences](ItalianLaw/Criminal/Offences.lean)

- whoever reads the body of art. 628 finds three to ten years for robbery, while the law is five to ten; for art. 625 one to six, while the law is two to six; for art. 646 up to three, while it is up to five. Fines are left out, since they do not count for limitation when custody is provided. Each entry is one form of its offence, with the limitation as if no circumstance beyond that form were present.
- doubling overturns the order of gravity. Killing on the road while drunk, by negligence, lapses after 24 years, exactly like intentional murder, and long after attempted murder (16). A death caused by negligence in the unlicensed exercise of a profession lapses after 20 years, a death that follows an intentional assault after 18.
- the list of art. 161 leaves out *concussione* (art. 317) and *peculato* (art. 314). Undue inducement, the lesser form of the same abuse, can stay open for 15 years and 9 months, the graver *concussione* for 15 years only.
- permanent disfigurement of the face (8 to 14 years) starts above the loss of a limb or of a sense (6 to 12) and above attempted murder (7 to 16). Judgment 83/2025 softened it only for facts of minor gravity.

## [Criminal/Procedure](ItalianLaw/Criminal/Procedure.lean)

- art. 33-ter gives the crimes of art. 73 of the drug act, without the circumstances of art. 80, to the single judge whatever the penalty: one judge alone can pass a sentence of twenty years, twice the ten above which art. 33-bis as a rule wants three. (The other crimes moved in this way are those of artt. 572 aggravated and 612-ter.)
- a maximum of exactly twenty years (drug trafficking) is on different sides of the line in the same article: "not less than twenty" puts it with life for the investigations (12 months instead of 6), "not more than twenty" with the middle band for the trial and in all.

## [Criminal/Punishment](ItalianLaw/Criminal/Punishment.lean)

- for *femminicidio* by an adult with one ordinary mitigating circumstance the special floor (24 years) equals the top of the range that art. 65 puts in the place of *ergastolo* (20 to 24): the penalty is fixed at exactly 24 years, and the court has nothing left to graduate. (With several the floor is fifteen years.)
- the stricter ban is not always the harsher one. Under art. 69-bis the increase comes first and the reduction is still granted on the result: +1/3 then -1/3 gives 8/9 of the penalty, less than what the milder ban of art. 69, fourth paragraph, allows at all.
- the ceilings of art. 66 for pecuniary penalties are still those of 1981 (€ 10,329.14 and € 2,065.83), while artt. 24 and 26, in force since 8 August 2009, set the ordinary maxima at € 50,000 and € 10,000. With several aggravating circumstances the "increased" fine is capped at about a fifth of the maximum without any; even with the tripling of art. 133-bis the cap on the *multa* stays below it.

## [Tax/Codes](ItalianLaw/Tax/Codes.lean)

- art. 367 D.Lgs. 141/2026 repeals the old rules on assessment, among them most of D.P.R. 600/1973, on the day on which the code enters into force, 7 August 2026, while art. 368 applies the code only from 1 January 2027. By the letter the days between have neither. The six other codes avoid this by tying the repeal to the application.
- art. 377 D.Lgs. 117/2026 fixes a day, not a tax period, while the company tax is owed by periods that need not be calendar years. For a financial year from July 2026 to June 2027 the two readings name different codes, and neither art. 376 nor art. 377 has a transitional rule. The statute of the taxpayer favours the first day, for changes of periodic taxes: [L:2000:212 art. 3] «le modifiche introdotte si applicano solo a partire dal periodo d'imposta successivo a quello in corso alla data di entrata in vigore delle disposizioni che le prevedono» The words look to the entry into force and not to a later day of application, so they do not settle it. The figures used in `CorporateTax` are the same in both codes.

## [Tax/CorporateTax](ItalianLaw/Tax/CorporateTax.lean)

- comma 3 switches off the provisions of comma 1 only. The losses of the first three periods are set off under comma 2, which borrows from comma 1 nothing but the manner of use. By the letter they outlive the sale of a company that has changed its activity. `alsoEarly` is the other reading; for it speaks that comma 3 goes on to limit "the losses" at the end of the period without a distinction.

## [Tax/FinancialReporting](ItalianLaw/Tax/FinancialReporting.lean)

- one word was lost when the rule passed into the new code. From 1 January 2027 it is open for a transfer in ordinary money of an individual, however large, whether the bank must report it; the day before it had to.

## [Tax/InheritanceAndGift](ItalianLaw/Tax/InheritanceAndGift.lean)

- the earlier gift counts at its value of today, so an increase in the hands of the donee uses up the allowance for later gifts. A flat worth 500,000 euro when given and 900,000 today leaves a child 100,000 of allowance and not 500,000: the next 500,000 cost 16,000 euro instead of nothing.
- the allowance can be used twice. Art. 134 adds earlier gifts to later gifts, and no article adds them to the inheritance: artt. 93 and 94 speak only of the value devolved by death. So a parent who gives a share up to the allowance and leaves the same by death transfers it all free of tax, while both by gift, or both by death, are taxed. Reading adopted: silence means no addition.
- the two halves of the rule clash. "One tenth for each year or part of a year" of the time *elapsed* gives more the longer one waits; "inversely" wants the contrary. Reading adopted: a tenth for each year or part of a year still *missing* to the five, which keeps "inversely"; `literalTenths` is the other one.
- the longer plan eases the quarterly burden so much that a larger tax is lighter by the quarter: at 20,000 euro a quarter costs 2,000, just above it 1,333.33. The quarterly burden of 20,000 euro comes back only at a tax of 30,000.

## [Tax/InvestmentIncome](ItalianLaw/Tax/InvestmentIncome.lean)

- the old articles still print 12.50 per cent, but [DL:2014:66 art. 3] «ovunque ricorrano, sono stabilite nella misura del 26 per cento» set the rate from outside, on gains of letters c-bis) to c-quinquies) «realizzati a decorrere dal 1° luglio 2014», and so does art. 1(23) L. 207/2024 ("e' pari al 26 per cento") for all gains of art. 5. A procedure of 2026 that follows the words of artt. 5 and 7 takes less than half of the tax due on ordinary gains. The new code prints 26.
- until 31 December 2026 a bank that pays out the account before the proof is fined 160 per cent of the tax on the money, by art. 53 D.Lgs. 346/1990. From 2027 art. 130 still forbids the payment in paragraph 2, but art. 49 of the code of penalties names paragraphs 1 and 3 and the duty of paragraph 4, where the old numbers 2 to 4 and 5 have become 1 to 3 and 5: it no longer names a fine for the money nor for the statements that are not sent on. Both remain breaches.

## [Tax/Penalties](ItalianLaw/Tax/Penalties.lean)

- the reform sets aside the principle of the milder law that stands in the same body of rules. For a violation of 31 August 2024 or before, not final yet, the two give different penalties exactly if the reform lowered the penalty.
- day 91 is by far the dearest day: it more than doubles the penalty, because the base doubles and the divisor falls on the same day. No other single day adds more than 0.45 per cent of the tax.
- in commi 2 and 4 who owes nothing pays more than who owes a little, because the minimum was written only for the case without tax. A very late return costs at least 250 euro if no tax is due, and less than that exactly for a tax below 333.34 euro; a corrected one 150 euro, and less for a tax below 300.
- comma 6 reduces the penalty of comma 3 and does not name that of comma 4. So for a small error who is found out owes 46.67 per cent and who corrects the return himself 50, before the reduction of art. 14, which he must use to come out better. For 10,000 euro of tax: 4,666.66 against 5,000.
- a return of the ninety-first day is the steepest step of the system. To day 90 the penalty for the omission is cut to a tenth of the minimum, and the tax is paid with 1.39 per cent. The day after, three times 25 per cent are due and voluntary correction is closed. The penalty on the tax is 54 times higher overnight. Supposed is that the tax fell due with the return and is paid with it. Reading adopted: "the minimum" is the sum of 250 euro and not the 120 per cent; if it were these, a tenth, 12 per cent, would be due to day 90 and the step would be from 13.39 to 75 per cent. [DLGS:2024:173 art. 14] «h) a un decimo del minimo, di quella prevista per l'omissione della presentazione della dichiarazione, se questa viene presentata con ritardo non superiore a novanta giorni» «La riduzione della sanzione e', in ogni caso, esclusa nel caso di presentazione della dichiarazione con un ritardo superiore a novanta giorni.»
- an inheritance return a few days late is punished harder than under the general rule. That rule cuts the penalty to a third within thirty days, which of 120 per cent would be 40, but yields to special laws, and the special rule says 45. [DLGS:2024:173 art. 7] «Salvo quanto diversamente disposto da singole leggi di riferimento, in caso di presentazione di una dichiarazione o di una denuncia entro trenta giorni dalla scadenza del relativo termine, la sanzione e' ridotta a un terzo.» [DLGS:2024:173 art. 47] «Se la dichiarazione e' presentata con un ritardo non superiore a trenta giorni, si applica la sanzione amministrativa del 45 per cento dell'ammontare dell'imposta liquidata o riliquidata dall'ufficio.»
- with two violations that differ in tax and in period the single penalty is empty. Its least factor is 1.2 · 1.5 · 1.25 = 2.25, more than two penalties can ever add up to, so the cap always decides and the penalties are just summed.
- between 50,000 and 100,000 euro of evaded tax who files nothing to evade commits an offence and who files a false return without fraud does not. The omission is treated as graver than the lie.
- if only the remaining debt counts, trying to pay can create the offence. Who owes 250,000 euro and pays nothing, without asking for instalments, is not punished; who asks for them, pays 170,000 and then fails is. In the other reading neither is.
- the two kinds of credit have separate thresholds that are not added up. 50,000 euro of each, 100,000 in all, are no offence, while 50,000.01 of the lighter kind alone are. Reading adopted: each paragraph is a threshold of its own.

## [Tax/PersonalIncomeTax](ItalianLaw/Tax/PersonalIncomeTax.lean)

- comma 8 cuts the ratios «nei commi 1, 3 e 5» to four decimals and does not name comma 10, into which this credit was moved from the budget law. Its ratio is therefore left exact here.
- the tax of an employee is not monotone. One euro more than 15,000 lowers it by about 1,144.65 euro, because the credit jumps from 1,955 to almost 3,100 euro (art. 13, comma 1, a and b). What the measures outside the code make of this step is shown in `loss_at_15000_iff`.
- under the code alone, and in whole euros, the only cliff of an employee is at 35,000 euro. There the 65 euro of art. 13, comma 2, end at once; the next 142 euro of income leave him worse off, and only from 35,143 euro does he have again what he had at 35,000.
- at the scale of a cent the truncation of the ratios makes thousands of small cliffs. Between 28,000 and 50,000 euro the credit falls by 19.1 cents at one go every 2.20 euro, so one more cent of income can cost more than 18 cents. The loss is never above 18.555 cents, save at 35,000 euro.
- from 35,000 to 40,000 euro two credits are withdrawn at once and the next 220 cents cost 119.20 cents: an effective marginal rate of 54.18 % under a nominal one of 33 %. (The same holds from 32,000 to 35,000.)
- the progression is upside down. An employee between 35,000 and 40,000 euro pays more on a further 220 cents than one above 50,000, however rich.
- the floor of letter a) disappears at 15,000 euro of *total* income. With 30 days of fixed-term work in the year and other income besides, one more euro cuts the credit from 1,380 to about 255 euro: a cliff of more than 1,125 euro.
- the percentages apply to the whole income, not to slices, so each threshold is a cliff. At 8,500 euro, exactly where the tax begins, 153 euro of the sum are lost at once, and an employee needs 186 euro more to be back where he was.
- it is more than the threshold of `loss_at_15000_iff`. An employee without other credits who earns 15,001 euro instead of 15,000 has over 129 euro less, although the income tax itself falls.
- for part of the year it does hurt. The credit is proportioned to the period of work, the sum is not. Who earns 20,000 euro in 180 days gets 960 euro; one euro more, and the credit is about 493.
- read to the letter, the last rule denies the credit to a taxpayer without any income, since the ratio of number 1) is then zero, while with one cent he would have 800 euro of it. (The other ratios are cut to four decimals; whether a ratio is zero is taken before the cut.) It has no effect on his own tax, which is zero anyway.
- the cut of 440 euro meets a credit that is already small. Above 200,000 euro a taxpayer without children has at most 4,000 euro of such expenses that count and a third of the credit of 760 euro, which is less than 440: he has nothing left. Even with three children at most 67 euro are left.
- the ceiling falls in steps, not slices. For a taxpayer without children who has 7,000 euro of such expenses, going over 100,000 euro costs 570 euro of tax, and at 43 % the next 1,000 euro of income only pay for that; with three children and 14,000 euro of expenses it is 2,000 euro.

## [Tax/ValueAddedTax](ItalianLaw/Tax/ValueAddedTax.lean)

- "part III of table A" changes its meaning on 1 January 2027, from 10 to 5 per cent. Laws and measures that name the old part are referred to the matching new one: [DLGS:2026:10 art. 170] «quando leggi, regolamenti, decreti, o altre norme o provvedimenti, fanno riferimento a disposizioni espressamente abrogate dal comma 1, il riferimento si intende alle corrispondenti disposizioni del presente testo unico, come riportate da ciascun articolo» «Salvo che sia diversamente previsto dal presente testo unico» The rule does not name contracts and price lists; if they name the part and not the rate, the reader of 2027 can find half the tax. Part II alone keeps its meaning; the part numbers II-bis and IV exist in one text only, so they cannot mislead.
- ten points are a threshold and not a deductible. A change of ten points is never adjusted, one of eleven is adjusted in full.
- the 85,000 euro are projected on the year, the 100,000 are not. Who starts on 1 October and receives 99,999 euro in 92 days, a yearly pace of almost 400,000, keeps the scheme to the end of the year, while a business of the whole year with 100,001 loses it at once.
- a cliff inside one invoice. After 99,000 euro of receipts, an invoice of 1,000 euro bears no tax and one of 1,001 euro bears tax on its whole amount, 220.22 euro at the ordinary rate.

## [Business/AntiLaunderingPenalties](ItalianLaw/Business/AntiLaunderingPenalties.lean)

- a grave breach of art. 42 alone costs a bank at most 50 000 euros: an operation for a trust seated in a high-risk country, whose owner has been identified and checked. Art. 62(1) lists chapters I to III of title II and leaves out chapter IV, where art. 42 stands. The usual case is another: who goes on because due diligence cannot be done breaks chapter I too, and risks 5 000 000 or more.
- with the reading adopted, one cent of advantage raises the greatest fine from 300 000 to 900 000 euros, and an advantage known to be small is treated better than one that nobody can determine.

## [Business/AssetFreezes](ItalianLaw/Business/AssetFreezes.lean)

- a sale by a designated person of his frozen house is void; of money or goods put at his disposal by others the decree only says that it is forbidden and fined, with the same fine. Nullity is tied to paragraphs 1 and 2, not to 4 and 5. Whether the general rules on contracts against the law make such an act void is not decided here.
- for a national decree the two articles give two starting days: art. 4-bis the day of adoption, art. 5(6) the day after publication in the Gazzetta Ufficiale. A transfer made in between is void by the first and not touched by the second. Neither rule gives way by its words: art. 5(6) names the decrees of art. 4-bis expressly. Who freezes from the adoption can invoke good faith (`freezerLiable`).
- the fine for breaches of the restrictive regulations of the Union names them by the wrong letter: letter g) of art. 1 is the law against laundering, the regulations are letter h). [DLGS:2007:109 art. 13] «qualsiasi violazione delle disposizioni restrittive previste dai regolamenti comunitari di cui all'articolo 1, comma 1, lettera g), del presente decreto»

## [Business/BusinessTransfer](ItalianLaw/Business/BusinessTransfer.lean)

- the tenant of a business takes over the contracts by law, but whether an assignment of the credits to him counts against third persons without notice to the debtors the text does not say: art. 2559 names the usufruct only, and art. 2562 extends to the lease only the article on the usufructuary.
- a sale of a business that is silent on names and contracts has opposite effects on its parts. The contracts that are not personal pass, a mark made of a derived firm name is presumed to pass, and the same words as a firm name do not pass unless the seller consents (in what form he consents art. 2565 does not say). On death, silence passes the firm name too.

## [Business/Companies](ItalianLaw/Business/Companies.lean)

- art. 2446 opens the procedure for a loss of more than a third and closes it only for a loss of less than a third. A loss of exactly one third asks for nothing in the first year, but forces a reduction of the capital if a larger loss came down to it in the second. The two tests differ at this point only.
- the year of grace of artt. 2446 and 2482-bis does not exist for small capitals. Up to one and a half times the minimum (75 000 euros for an s.p.a., 15 000 for an s.r.l.) every loss over one third takes the capital below the minimum, and the meeting must act at once.
- art. 2482-ter measures the loss against number 4) of art. 2463, 10 000 euros, although the later paragraphs of that article let an s.r.l. live with one euro, and nothing coordinates the two. If the reference is taken at its word, a small s.r.l. that loses more than a third must raise its capital to 10 000 euros, more than it needed to be founded, or be transformed. The text does not decide it: such a capital was under 10 000 euros before the loss and is not brought there by it. So the minimum is an input of `mustRecapitalize`; this is the first reading, the next theorem the second.
- outside the capital market nothing limits the share of its own capital that an s.p.a. may hold. For every capital the purchase of all shares but one cent is lawful if the free funds suffice; what this does to the meeting is in `Meetings.lean`.

## [Business/Consortia](ItalianLaw/Business/Consortia.lean)

- two paragraphs of one article ask for different forms, and they part in one case only: a contract signed digitally under art. 24 can be registered and have effect, but the network cannot become a legal subject on it.

## [Business/Consumers](ItalianLaw/Business/Consumers.lean)

- the two ways of counting do not meet. Twelve months from the start and then fourteen days may end one day later than fourteen days and then twelve months, when 29 February lies between them. A professional who informs the consumer on the last useful day then has a longer period to bear than one who never says anything.
- art. 59-octies treats the consumer who was never told of the right unlike art. 53. Withdrawal from a distance sale then ends twelve months after the first period; for a financial service the text takes the last limit away and names no other end.
- the liability has outgrown the action. Whenever the period of liability is longer than the limitation period, there are days on which the seller answers for a new defect but the consumer can no longer sue, unless the seller hid the defect with intent.
- the coordinated cases across Member States have a lower maximum than the others for every professional with a turnover below 250 million euros, or whose turnover is not known. Below 125 000 euros of turnover the maximum is even less than the ordinary minimum of 5 000 euros; which of the two then holds is not said.

## [Business/Cooperatives](ItalianLaw/Business/Cooperatives.lean)

- art. 5 of L. 142/2001 asks that withdrawal and exclusion of the working member follow artt. 2526 and 2527. In the text in force these rule neither: they are about financial instruments and about the requirements for admission. Withdrawal and exclusion of members are in artt. 2532 and 2533.

## [Business/Copyright](ItalianLaw/Business/Copyright.lean)

- silence on exclusivity has opposite effects. The publisher of a play is presumed to have the exclusive right to print it; the theatre has no exclusive right to stage it.
- a publishing contract that says nothing of the number of copies is saved if it is by edition (one edition, at most 2000 copies) and void if it is for a term.
- for an opera, art. 139 raises to five years the term of the second paragraph of art. 127, which holds in silence, but not the greatest term that can be agreed, which is in the first. So a clause of three years is void as too long, and what takes its place, by the reading adopted in `publicationDeadline`, is a term of five years from the request.
- two rules of the same chapter are not fitted to each other. For a scientific book art. 130 lets the publisher pay a lump sum; art. 107, whose contrary pacts are void, admits one in a contract of today if the author's part is merely accessory and the costs of the calculation are out of proportion. Art. 107 leaves untouched the right to pay under other provisions, [L:1941:633 art. 107] «fatto salvo il diritto al compenso previsto da altre disposizioni di legge», but does not say whether art. 130 is one of them, and art. 118 submits the publishing contract to both: [L:1941:633 art. 118] «e' regolato, oltreche' dalle disposizioni contenute nei codici, dalle disposizioni generali di questo capo e dalle disposizioni particolari che seguono».

## [Business/CorporateLiability](ItalianLaw/Business/CorporateLiability.lean)

- [DLGS:2001:231 art. 8] «La responsabilita' dell'ente sussiste anche quando: a) l'autore del reato non e' stato identificato». But whether art. 6 or art. 7 applies depends on the position of the author, and the decree does not say which rule holds when it is unknown. The choice can decide the case.
- the ceiling of 200 million lire in art. 12 can never bind for one crime fined in quotas, special increases apart. The quota is fixed at 200 000 lire and there are at most 1000 of them, so half of the fine is at most 100 million. The ceiling equals the largest product before the halving. It can bind only for the fines on turnover of art. 10, paragraph 3-bis.
- artt. 10–12 never got amounts in euros, and art. 51 of D.Lgs. 213/1998 does not say whether the quota or the fine is converted and rounded. For amounts that are not themselves to be paid, art. 4 of the same decree keeps decimals ([DLGS:1998:213 art. 4] «due cifre decimali per gli importi originariamente espressi in migliaia di lire»), but does not say either whether a quota is one of them. If the quota is rounded, the lowest quota is 258 euros and the highest 1549. A hundred lowest quotas make 25 800 euros one way and 25 822 the other; for a thousand of the highest the difference is 370 euros.
- the lower of two turnovers counts, and the second is that of the year before the sanction. An entity that has stopped trading by then is fined a percentage of nothing, however large it was when it committed the crime; what is left is the floor of twenty million lire that art. 12 sets for every case.
- hidden accounts change the scale. If the turnover is not known the lowest fine is 3 million euros; whoever shows a turnover below 60 million cannot be fined that much at all (the increase by a third for repeated offences apart).
- art. 22 has no outer limit for the interruptions it names. [DLGS:2001:231 art. 22] «Interrompono la prescrizione la richiesta di applicazione di misure cautelari interdittive e la contestazione dell'illecito amministrativo». The decree neither counts the requests nor caps their effect: for every number of days some series of timely interruptions, five years each time, keeps the claim alive longer. A charge in time stops the clock altogether until the final judgment. The limit is elsewhere, and for the charge only: it depends on the limitation of the crime. [DLGS:2001:231 art. 60] «Non puo' procedersi alla contestazione di cui all'articolo 59 quando il reato da cui dipende l'illecito amministrativo dell'ente e' estinto per prescrizione.»

## [Business/Finance](ItalianLaw/Business/Finance.lean)

- the step free of a bid is a tenth of the votes. From 31 % two steps make a majority without any bid, if they are not counted together (see `Step.consolidates`), and after the second the rule no longer applies. Whoever holds exactly 30 % may not take one more vote.
- but not the reverse. The right to buy starts at 90 per cent, the unconditional duty only at 95. From 90 up to 95 per cent the offeror who restores the float can force the minority out, while the minority cannot force the offeror to buy; at exactly 90 per cent this holds even without a float.
- the references of art. 110 to the paragraphs of art. 14 as now in force are one too low. [DLGS:1998:58 art. 110] «Nel caso in cui il diritto di voto venga esercitato, si applica l'articolo 14, comma 5. L'impugnazione puo' essere proposta anche dalla CONSOB entro il termine indicato nell'articolo 14, comma 6.» Paragraph 5 does not say what happens to the resolution, and paragraph 6 sets no time limit of its own. By a note to art. 14 the version before 2015 goes on applying until the implementing regulation is in force; whether that has happened, and the older numbers, are not in the text read here. [DLGS:1998:58 art. 120] «si applica l'articolo 14, comma 6. L'impugnazione puo' essere proposta anche dalla Consob entro il termine indicato nell'articolo 14, comma 7.» is right.
- the pecuniary scale of the administrative offence is higher than that of insider dealing as a crime, for the same amount to be multiplied; the two meet only from 1.5 million euros on. The crime adds prison, and only its fine may be measured on the product instead of the profit.
- below a turnover of 250 000 euros (625 000 for the lists) the lowest fine is above the highest one, and the range is empty. Only the discretionary scale, for a result that is [DLGS:1998:58 art. 187-ter.1] «sproporzionatamente basso», leaves a lawful amount.
- a cliff. An advantage equal to the maximum leaves the maximum as it is; one cent more triples it. Confiscation apart, an offender who gained exactly the maximum loses nothing by the fine, one who gained a cent more may lose twice the gain. The multiple applies [DLGS:1998:58 art. 187-ter.1] «purche' tale ammontare sia determinabile».

## [Business/FinancialAdvisers](ItalianLaw/Business/FinancialAdvisers.lean)

- art. 1 counts four classes of clients as professional; art. 30, in the wording that applies from 29 January 2027, names only two of them. For a private person treated as professional at his request, who was covered before, and for the pension bodies, its text does not say whether the seven days and the other rules on off-premises offers hold.
- a contract for investment advice signed at a retail client's home has no effect for seven days when an autonomous adviser or an advice company concludes it, while art. 30 does not suspend the same contract with a bank or a *Sim*: paragraph 6 there names the services of letters a, c, c-bis and d, and advice is letter f.

## [Business/InsideInformation](ItalianLaw/Business/InsideInformation.lean)

- a company whose turnover cannot be determined has a highest fine for artt. 16 and 20, but none for late publication (art. 17), insider lists (art. 18) and managers' dealings (art. 19): the sum there is only for a turnover amount that is too low.

## [Business/Insolvency](ItalianLaw/Business/Insolvency.lean)

- art. 170 moves the suspect period back to the application for a composition, but the five years still run from the act. If the composition fails after a long time, an act stays inside the suspect period while the action against it is barred before the liquidator is appointed: a gift of January 2020, an application of December 2021, a liquidation opened in February 2025.
- a vote against can carry the plan. In a class of 100 where 40 vote in favour and nobody else votes, the plan fails; when 15 more vote against, half of the class has voted, two thirds of those in favour, and it is approved. A creditor who wants to stop the plan does better by staying silent.
- art. 109, paragraph 5, says when secured creditors do not vote: its fourth sentence (paid in money, in full, within 180 days) and its fifth (30 days for wages). The sixth sentence then refers to [DLGS:2019:14 art. 109] «le condizioni di cui al terzo e quarto periodo». The third sentence only sends to art. 112 and states no condition; the fifth is left out.
- the words [DLGS:2019:14 art. 112] «piu' favorevole» have no exception for full payment. If the treatment is the percentage paid (the reading of `relativePriority`), a dissenting class paid in full blocks a plan that also pays a junior class in full, although nobody is harmed.

## [Business/InternalReports](ItalianLaw/Business/InternalReports.lean)

- the two bodies of law part where the accused cannot defend himself without the name and the reporter does not consent. Under these articles the name may be told; in the disciplinary case under D.Lgs. 24/2023 it may not, and the report cannot be used.
- art. 4-undecies(3) still orders the application of two paragraphs that have been repealed. For reports from 15 July 2023 the sentence points to nothing, and the article does not name what took their place.
- the same report on the same bank can be seen or not according to the act under which the authority received it.

## [Business/InvestmentContracts](ItalianLaw/Business/InvestmentContracts.lean)

- of these four nullities, the one on collateral by transfer of title, which exists for retail clients only, is the only one that no provision reserves to the client: paragraph 3 of art. 23 refers to paragraphs 1 and 2 alone. In the reading adopted for `mayInvoke` the firm itself may then invoke it.
- since the repeal, art. 32-ter excludes private professional clients by a reference to a paragraph without content; they are the only investors for whom the text gives no answer.

## [Business/InvestmentServices](ItalianLaw/Business/InvestmentServices.lean)

- for a firm that is no bank, the written consent of the client makes the use of his securities lawful, but art. 22 has no such exception for the use of his money: it stands in the sentence on instruments only.
- the penalties printed in artt. 167 and 168 are not those that apply. The law of 2005 doubles them, but in the readings adopted for `fineEuros` only the lower ends move: arrest from one year instead of six months, still up to three years.
- in a contract for investment services a clause that leaves the price to usage is void and nothing is due under it, but art. 190 has no fine for it: it names paragraphs 1 and 4-bis of art. 23 and passes over paragraph 2. In a contract on a structured deposit or another product of a bank the same clause is fined, because art. 190 names art. 25-bis whole, which makes art. 23 apply.

## [Business/Meetings](ItalianLaw/Business/Meetings.lean)

- in an s.p.a. outside the capital market the second call of the extraordinary meeting may be harder than the first. More than half of the whole capital suffices on the first call, two thirds of the capital represented on the second. With everybody present 60 % amend the statute on the first call and fail on the second.
- [RD:1942:262 art. 2357-ter] «Il diritto di voto e' sospeso, ma le azioni proprie sono tuttavia computate ai fini del calcolo delle maggioranze e delle quote richieste per la costituzione e per le deliberazioni dell'assemblea.» A closed s.p.a. may buy its own shares without a cap (see `Companies.closed_company_may_buy_almost_all`). When it holds half of them, no extraordinary resolution can pass on the first call; when it holds two thirds, none can pass on any call, not even the one that would cancel the own shares. Reading adopted: own shares count in the capital of which the quorum and the majority are a fraction, and are not themselves represented.
- [RD:1942:262 art. 2479-bis] «almeno la meta'» is not a majority, and the article does not say whether it takes the place of the absolute majority or is added to it. If it takes its place, in an s.r.l. of two equal members either one alone amends the deed against the other, while an ordinary matter needs both of them; if it is added, neither can.
- on the capital market one fortieth of the capital may sue the directors for the company, but a twentieth is needed to stop the company from waiving or settling the claim. Between 2.5 % and 5 % the minority may bring an action that the majority can take from it (art. 2393-bis applies the last paragraph of art. 2393 to that action), unless the statute sets its own share for the action, which then holds for the veto too. In closed companies the two shares are the same.
- the complaint to the court moved from art. 2409 to art. 2396-quater in 2026, and two articles still send the reader to the old place. [RD:1942:262 art. 2409] «ARTICOLO ABROGATO DAL D.LGS. 27 MARZO 2026, N. 47» [RD:1942:262 art. 2477] «Si applicano le disposizioni dell'articolo 2409 anche se la societa' e' priva di organo di controllo.» [RD:1942:262 art. 2545-quindecies] «I fatti previsti dall'articolo 2409 possono essere denunciati al tribunale» (citing article, cited article) and the articles of this chapter repealed by D.Lgs. 47/2026.
- in an s.r.l. the duty to appoint a supervisory body or an auditor depends on any one limit, the short balance sheet on two of three. A company that owns land worth 5 million euros, without revenue or staff, may keep the accounts of a micro-enterprise, without cash flow statement, and without notes if a few facts stand at the foot of the balance sheet, and must appoint one of the two.

## [Business/NonCompetition](ItalianLaw/Business/NonCompetition.lean)

- a pact that states no duration has opposite effects. Between traders, and for the seller of a business, it holds for the longest time that the law allows; for a worker it is void.
- a pact of six years is cut to the limit for a worker, a seller and a trader; for an agent, whose limit is the shortest, the article states the limit but not what happens beyond it.
- silence on the money is fatal to the pact of a worker and harmless to that of an agent: there the pact is void, here the court fills the gap.

## [Business/PackageTravel](ItalianLaw/Business/PackageTravel.lean)

- one failed service, if the failure is not slight, gives claims that expire at different times. After two years the reduction of the price and the ordinary damages are lost, while the damages for the holiday ruined by the same failure can be claimed for one more year at least. This is no oversight: art. 51-quater, which sets two years, reserves art. 46 in words.

## [Business/PaymentServices](ItalianLaw/Business/PaymentServices.lean)

- the unconditional right to the refund of a direct debit has a condition. The paragraph that grants it reserves the one that lets the framework contract exclude the refund, so a payer who authorized the debit with his own bank and was told four weeks before can be left without it. Art. 14 does not repeat the reservation: [DLGS:2010:11 art. 14] «Il diritto del prestatore di servizi di pagamento di rifiutare il rimborso di cui al comma 2 non si applica nel caso di cui all'articolo 13, comma 3-bis.» Reading adopted: this forbids a refusal where the right exists, and does not give back a right that the contract has excluded, since only art. 13 says when it exists.

## [Business/RoadHaulage](ItalianLaw/Business/RoadHaulage.lean)

- two provisions in force give a different source for the price of a contract not in written form, and neither says which goes first. Art. 83-bis(4) leaves it to the parties and names these contracts expressly; art. 6(6-bis) says that it is determined on the basis of the published costs, with no exception for a price agreed by word of mouth. For written contracts they agree. Reading adopted in `priceBasis`: the second, which is on these contracts alone; the other reading keeps it for contracts in which no price was agreed.
- if "written form" means the same in both articles, the exemption of art. 11(2) never has an effect. It asks for a contract in written form and then takes away art. 7(4) and (5), which apply only to contracts that are not in written form. It has some effect only if a signed contract that lacks an element, and so counts as unwritten by art. 6(6), is still written for art. 11(2); the text does not say so.

## [Business/SecuritiesAccounts](ItalianLaw/Business/SecuritiesAccounts.lean)

- for the right to vote only the opening of the meeting counts: a communication that arrives before it admits the holder whether the last day was kept or not. The late intermediary may still have to answer for the delay (`answersTo`).
- art. 190.1 fines an intermediary for a breach of the article on identification, but not an issuer that refuses the request its members are entitled to or does not publish it; the issuer is fined only for the register. No other article of the act has a fine for a breach of art. 83-duodecies.

## [Business/SecuritiesOffers](ItalianLaw/Business/SecuritiesOffers.lean)

- art. 101, paragraph 5, orders equal information in offers of other products addressed only to qualified investors, but art. 100, paragraph 3, letter a, takes every such offer out of the chapter in which art. 101 stands. The paragraph keeps its use for offers addressed only to special categories of investors that no exemption of art. 100 covers.

## [Business/ShareholderAgreements](ItalianLaw/Business/ShareholderAgreements.lean)

- art. 2351 sets a limit for shares without a vote and a limit for shares with many votes, but none for the two together. With half of the capital without a vote and ten votes for each share of the founders, the founders have more votes than all others as soon as they hold more than one part in 22 of the capital, less than 5 per cent. All shares have the same nominal value here.
- the Code has two limits of five years on ties to shares, and only one says what happens beyond it. An agreement of the shareholders for six years is cut to five; a ban of six years in the statute is not allowed, and art. 2355-bis, unlike art. 2341-bis, has no words that reduce it.

## [Business/ShareholderProxies](ItalianLaw/Business/ShareholderProxies.lean)

- a dead reference. The paragraph on electronic signatures to which art. 135-novies(6) sends the reader has been repealed, so the article itself no longer says which signature a proxy needs.
- the exemption is lost by leaving the recommendations out: 201 members asked on specific proposals without a word of advice are solicited, with advice they are not.
- art. 194 does not list the article on the information given to shareholders. Unsuitable or incomplete information is fined under it only as far as it also breaks the regulation of the Consob or another article on the list; otherwise it leads to damages alone, with the burden of proof on the promoter.

## [Business/SupplyChains](ItalianLaw/Business/SupplyChains.lean)

- the first of the three tests for meat decides nothing: whatever passes it also passes each of the other two.
- the payments left out by paragraph 3 are left out of letter a) only. The same buyer, a public health body or a maker of wine, stays bound to the days of letter b) for a single delivery.
- by the definition printed in the decree itself the raised rate for food is four points below the ordinary rate of the general law on late payment, which the decree leaves open to the supplier; only by the other reading is it higher. The text does not settle which one holds.

## [Business/TakeoverBids](ItalianLaw/Business/TakeoverBids.lean)

- that the bidder is not bound by such rules does not by itself give the board a free hand: without any vote of the assembly, and with articles that are silent, a defence is forbidden against him as against any other bidder.
- the article on fines for takeover bids names the bidder's breaches and the statement of the target's board, but not a defence taken without the assembly, for which art. 104 itself keeps only the liability of the directors.

## [Business/Timeshare](ItalianLaw/Business/Timeshare.lean)

- for a partnership or a sole trader established in Italy the text does not settle whether the guarantee is needed, and with it whether a contract that does not mention one is void.
- *in the wording only:* the form is in paragraph 6 of art. 72, not in paragraph 4, and the article speaks of annexes III to VI where art. 71 names II-bis to II-quinquies; art. 74 repeats the first error and looks for the form in annex VII, where art. 72 names II-sexies; art. 72 names art. 76 for the ban on payments in advance, which is in art. 75.
- selling a timeshare as an investment is forbidden by paragraph 3 of art. 70, but art. 81 fines only paragraphs 1 and 2: of all the duties listed here it is the only one without a fine in this chapter. Art. 79 leaves the consumer the tools of art. 27, on unfair practices, which are not modelled.

## [Business/Utilities](ItalianLaw/Business/Utilities.lean)

- two rules on the cost of leaving stand side by side. D.L. 7/2007 gives every user on standard terms the right to leave at any time and lets the operator charge no more than its real costs; the code, which is later, says that a user who has the right to leave before the end owes nothing but the equipment he keeps. The code repeals nothing here: it keeps the other act in force, and does not say which rule prevails or whether its own covers that right too. For a line whose closure costs 30 euros the answers are up to 30 euros, and nothing. (Not in question for services without numbers, nor for a large business with a service between machines, which the code's rule leaves out.) [DLGS:2003:259 art. 98-septies-decies] «Ove un utente finale abbia il diritto di recedere da un contratto», «prima della scadenza contrattuale concordata», «Restano ferme le disposizioni di cui all'art. 1 del decreto legge 31 gennaio 2007 n. 7»

## [Labour/Contracts](ItalianLaw/Labour/Contracts.lean)

- from 1 January 2027 the law itself leaves one reason, replacement. Where no collective agreement has provided cases, a business need of the employer can no longer carry a contract beyond twelve months; the parties' own power to name it ends with the year 2026. Seasonal activities and public bodies need no reason at all.
- the limit of twenty-four months, meant to hold however long the interruptions, is one of three that add up. Where no collective agreement says otherwise, one firm may have the same person in the same duties for seventy-two months, three times the general limit, without ever employing them permanently itself. In the last thirty-six it is the agency that must employ them for an indefinite term. [DLGS:2015:81 art. 19] «indipendentemente dai periodi di interruzione tra un contratto e l'altro»
- the law treats an employer who signs a new contract after the term worse than one who signs nothing. At every distance from the expiry up to the end of the cooling-off, a new written contract makes the relation permanent, while letting the worker simply go on for as many days does not; that only costs the supplement (`continuationSupplement`). Seasonal activities and the cases of collective agreements are free of the interval, and going on is tolerated only within the longest duration: [DLGS:2015:81 art. 22] «Fermi i limiti di durata massima di cui all'articolo 19»
- a contract of exactly six months is short for art. 21 and long for art. 22, and so gets the more lenient rule of both. [DLGS:2015:81 art. 21, 22] «fino a sei mesi» «inferiore a sei mesi»
- both maxima are dead letters. No contract of six months reaches fifteen days of trial by the ratio of one to fifteen, nor any contract under twelve months thirty; the most are twelve and twenty-four. (A month has at most 31 days.)
- if a fraction of a request is no request, then in a firm of fewer than twenty-five employees, or with fewer than ten entitled, no request ever has to be met: the limits of art. 2120 come to less than one, and the right to an advance exists only in larger firms unless a more favourable agreement grants it.

## [Labour/Dismissal](ItalianLaw/Labour/Dismissal.lean)

- with a small employer both bounds of the award for an unjustified dismissal are now higher for the workers hired since 7 March 2015 than for those hired before, at every length of service: from 3 to 18 months of pay against 2.5 to at most 14. Only the numbers of months are compared: the monthly pay is not defined in the same way in the two acts, and under the older one the employer may choose to hire the worker again instead.
- for five to nine workers the first time limit is half of forty-five days. That is no whole number of days, and the law does not say how to round it.
- the better case may bring less money. A worker whose dismissal rests on a fact that never happened, and who wants money instead of the job, can obtain at most 12 + 15 = 27 months of pay, and besides the pay from the ruling until the relation ends; one who is only found to have been dismissed without sufficient reason, up to 36. As long as at most eight months pass after the ruling, the greatest amount is lower in the better case. [DLGS:2015:23 art. 3] «relativa al periodo antecedente alla pronuncia di reintegrazione» (Social contributions are left out.)
- judgments 194/2018 and 150/2020 removed seniority as the sole measure from what the court may award, but the offer of art. 6 still follows it alone. Since then the statutory offer stays below the *least* that an unjustified dismissal costs in court for everyone with less than six years of service.
- a written dismissal without reasons, such as one that only refers to a clause, has no effect at all for a worker of a small employer hired before 7 March 2015, but ends the relation against an indemnity for all others whom that act covers, those of large employers included.

## [Labour/DomesticWork](ItalianLaw/Labour/DomesticWork.lean)

- by the reading of `leaveDays`, with the four weeks of the decree none of the numbers of the act and of the Code has any effect left: neither duties nor seniority nor hours a day change the leave.
- art. 2245 of the Code still reads that nothing is due after dismissal for fault or resignation; since the act of 1982 it is due then too. The like exception in art. 17 of the act of 1958 had been struck down before, by judgment 85/1972. [RD:1942:262 art. 2245] «salvo il caso di licenziamento per colpa di lui o di dimissioni volontarie» [L:1958:339 art. 17] «salvo che si tratti di licenziamento in tronco»

## [Labour/IndependentWork](ItalianLaw/Labour/IndependentWork.lean)

- a term of sixty-one days that two firms may agree on in writing and without unfairness has no effect if the one who waits for the money is a protected self-employed worker. A term up to sixty days must still pass `Interest.TermClause.validByDecree`: [L:2017:81 art. 2] «Le disposizioni del decreto legislativo 9 ottobre 2002, n. 231, si applicano, in quanto compatibili, anche alle transazioni commerciali tra lavoratori autonomi e imprese».
- a worker who asks for review after the day of the decision can receive the answer in time and still after the last day to correct it, since one term runs from the request and the other from the decision.
- a rider who was paid nothing in the last year can get nothing by this indemnity, however grave the breach.

## [Labour/Internships](ItalianLaw/Labour/Internships.lean)

- a host with exactly twenty permanent employees is under no letter: b ends at nineteen, c begins above twenty.
- by the words of para. 723 the months worked before the ruling are not turned into employment by it, however long they were. Whether general rules on subordinate work, such as art. 2094 of the Code, reach them, the paragraph does not say.

## [Labour/LabourSupply](ItalianLaw/Labour/LabourSupply.lean)

- the quota does not limit how many lent workers a firm may have. Workers whom the agency employs permanently are exempt when sent for a fixed time, so that any number of them is lawful, even beside no permanent staff at all.
- the fine stops growing where the offence is largest. From a thousand days of work on, for instance ten workers for a hundred days, unlicensed supply costs no more however long it goes on.
- the remedy of the worker depends on the interest of the employer, not on his own. A secondment far away, or to other duties, without consent or reasons gives him no claim against the host under this article as long as the employer has an interest.

## [Labour/ParentsAndLeave](ItalianLaw/Labour/ParentsAndLeave.lean)

- of the five limits written in art. 32 two never bind. The general limit of ten months cannot be reached: a father who takes three months raises it to eleven, and with one who takes less the parents stay under nine. The father's six months do not bind either, since whoever takes more has taken at least three and is entitled to seven. The rule is equivalent to: mother six, father seven, together eleven.
- the sentence on the single parent does not mention the rate of 80 per cent. Read literally, a parent alone gets 30 per cent for nine months (270) where a couple gets 420 for the same nine: the parent who has nobody to share with is paid least. Whether the higher rate extends to them the text does not say. A parent with sole custody by order of the court is treated better: to him or her goes the paid leave [DLGS:2001:151 art. 34] «riconosciuto complessivamente alla coppia genitoriale».
- the step at six hours turns the order of the working days round. A mother with a contract of six hours a day works four; one with a contract of any length between five and six hours works more than she does, for less pay.

## [Labour/PartTime](ItalianLaw/Labour/PartTime.lean)

- damages are promised to the worker whose contract is incomplete, not to the one whose part time cannot be proven at all. He is declared full time, but for the time before the ruling the article gives him only the pay and the contributions for the work done.
- a pupil of an evening school may take back the consent, a university student may not: the decree refers to the first paragraph of art. 10 of L. 300/1970, and universities are named only in the second. Reading adopted: a university is none of the schools that the first paragraph lists.
- whoever has the strongest claim is not named in the rule against retaliation. It protects the requests of paragraphs 4 and 5, which give a priority, and passes over paragraph 3, which gives the sick worker a right; he must look to the general rules.

## [Labour/SocialSecurity](ItalianLaw/Labour/SocialSecurity.lean)

- the thirteen weeks that open the right (art. 3) are counted without excluding weeks already used, the duration (art. 5) with that exclusion. A person can therefore be entitled to a benefit of no length at all.
- no benefit can begin on the ninth day. An application of the eighth day is paid from that day, one of the ninth from the tenth: the first day of delay costs two.
- building firms have the longer overall limit on paper (30 months against 24) and the shorter one in fact. Since the halving for solidarity contracts is denied to them, they stop at 30 months where a firm under the general limit can reach 36.
- the reform of 2000 did not simply raise the cover. From 6 to 10 per cent it gives a sum where there was nothing, from 11 to 15 per cent a single sum where there was an annuity; only in these two bands does the kind of compensation change. The two degrees do not measure the same thing: the older one is the loss of fitness for work, the newer the harm to body and mind, so that one injury may have different degrees under the two.

## [Labour/SportsWork](ItalianLaw/Labour/SportsWork.lean)

- a mandate with no term is not weaker than one with a term: it gives the agent the longest time that can be agreed.

## [Labour/Trial](ItalianLaw/Labour/Trial.lean)

- a trial prolonged for absence can outlast the freedom that it is meant to give. From the end of the sixth month the act on dismissals applies in every case, though the trial still runs and art. 2096 lets each party leave freely. [L:1966:604 art. 10] «in ogni caso»

## [Labour/UnionRights](ItalianLaw/Labour/UnionRights.lean)

- the least number of paid hours falls when a unit grows past 200 employees: 200 hours a year with 200 employees, 96 with 201. If the eight hours were for all leaders together it would fall no less.

## [Labour/Whistleblowing](ItalianLaw/Labour/Whistleblowing.lean)

- number 3) of art. 2(1)(q) is only for those who, [DLGS:2023:24 art. 2] «sono diversi dai soggetti di cui al numero 2)». So by the letter of art. 3(2) the report of a breach of the 231 model that is no breach of Union law is covered in a firm outside the acts of the annex and not in a firm within them, such as one in financial services, although art. 4 wants the channel in the models of both.
- the sentence that extended the decree to breaches of restrictive measures of the Union was added to art. 1 alone. Art. 3(2) still limits private organisations to [DLGS:2023:24 art. 3] «numeri 3), 4), 5) e 6)», or to number 2, of a list in which these breaches do not stand. So for every private organisation that must have a channel the text leaves open whether the report of such a breach, as such, is covered; in the public sector it is.

## [Labour/WorkingTime](ItalianLaw/Labour/WorkingTime.lean)

- art. 6(2) empties the limit that art. 4(2) declares insuperable in every case. Where a collective agreement provides for compensatory rest (art. 5(5)) and the worker has had it, the overtime is left out of the average altogether, and the length of that rest is not asked. If all overtime above forty hours is of that kind, every number of hours passes the test of the average; only the rest periods still bind.
- the decree does not fix the night period, only its least extent, and nobody is told to choose. The same evening shift (22:00 to 01:00) makes a night worker if the period is 22–05 and does not if it is 24–07.
- the amounts printed in art. 18-bis(3) and (4) are not those due. In every case the real minimum and maximum are higher, 2.4 times for hours and rest and 1.2 times for leave, for an employer already punished 2.8 and 1.4 times.
- repetition of a missing weekly rest is counted in reference periods of the *average* of art. 4, not in weeks. An employer of five workers or fewer who never grants the weekly rest stays in the lowest tier for eight months, and for two years where a collective agreement has set a reference period of twelve months for the average, which has nothing to do with the weekly rest.
- art. 18(2) offers the two limits as alternatives (*ovvero*), but they agree only for the day. Whoever respects the first respects the second; the second also admits weeks of up to 91 hours, so the limit of 72 hours never binds an employer who relies on the hours of rest. Collective agreements may set other limits, and the average of the year, 48 hours a week, holds beside both.

## [Public/AdministrativeJustice](ItalianLaw/Public/AdministrativeJustice.lean)

- here the statute has a rule for limits counted backwards, on which art. 155 of the code of civil procedure is silent; but paragraph 5 extends only the *proroga* of paragraph 3 to Saturdays. By the letter a backward limit may therefore end on a Saturday, a forward one may not. `free` adds the day that *giorni liberi* leaves out. August does not count, save in interim proceedings.
- the right to be answered dies before the right to be paid for not having been. After the year of art. 31 the claim to a decision is lost, while the 120 days for damages only begin with its end; a claimant who let the year pass can obtain money for the delay but not the end of it, unless the application is made anew. Here for a procedure due on 1 March 2027, with and without August added to the year.
- [DLGS:2010:104 art. 71] «l'istanza di regolamento di competenza notificata ai sensi dello stesso articolo 15, comma 2» points to an application and a time limit that art. 15(2) does not hold. That paragraph, in the text in force since 2012, orders the court to decide on competence before the interim application; only paragraphs 4 and 7 name a number of days. By its letter the clause of art. 71(4), which lets a party put off the decision, refers to nothing.

## [Public/AdministrativeProcedure](ItalianLaw/Public/AdministrativeProcedure.lean)

- [L:1990:241 art. 10-bis] says «sospende» and «ricominciano a decorrere» in one sentence, which are the words for a suspension and for a new start. The two readings differ by exactly the days already used, so that a notice on the last day either leaves nothing or doubles the time. The text does not settle it: `fresh` is an argument.
- art. 20 refers to paragraphs 2 and 3 of art. 2 and not to paragraph 4, which allows limits between 91 and 180 days. For these it names no day on which silence would become consent, although it does not list them among the exceptions and says [L:1990:241 art. 20] «Il silenzio assenso non si forma nei soli casi in cui la domanda non sia stata ricevuta dalla amministrazione competente o sia priva degli elementi indispensabili». On the other side paragraph 4 of art. 2 sets the longer limits by the same decrees, [L:1990:241 art. 2] «i decreti di cui al comma 3». Whether silence is consent there stays open.
- where no law or decree sets another limit, the steps between administrations cannot fit into the procedure they belong to. The conference with a sensitive interest has a fixed term of sixty days and art. 17-bis gives ninety, while the procedure has thirty, and art. 14-bis declares the final limit untouched. The limit can only be kept if the others answer before their time.
- after six months a favourable act obtained by a falsehood that is discovered but not yet finally judged can no longer be annulled. The administration that holds the proof in the seventh month must wait for the criminal judgment. Another way stays open, [L:1990:241 art. 21-novies] «fatta salva l'applicazione […] delle sanzioni previste dal capo VI del testo unico»: for a false declaration, the loss of [DPR:2000:445 art. 75] «benefici eventualmente conseguenti al provvedimento emanato sulla base della dichiarazione non veritiera», for which no time limit is written.
- the provision that fixes the start of this second term (art. 2(4) of D.Lgs. 222/2016) still calls it [L:1990:241 art. 21-novies] «il termine di diciotto mesi di cui all'articolo 21-nonies, comma 1», while the article itself, in the text in force since 18 December 2025, says six. Reading adopted: the reference follows the article. Read by the letter, a neighbour's complaint about a SCIA of 1 March 2027 could be acted on until October 2028 instead of October 2027.
- art. 29(1) still extends to every administration [L:1990:241 art. 29] «25, commi 5, 5-bis e 6», of which the last two were repealed in 2010.

## [Public/Arbitration](ItalianLaw/Public/Arbitration.lean)

- an oral arbitration agreement is void, but a party who takes part and does not object in his first defence after the arbitrators accepted can no longer challenge the award for that reason, unless the dispute was one that cannot go to arbitrators. (For an award with the effects of a judgment; for the other kind see `contractualAwardVoidable`.)

## [Public/AttachmentOfClaims](ItalianLaw/Public/AttachmentOfClaims.lean)

- one cent more of claim, from 1,100.00 to 1,100.01 euro, blocks 600.01 euro more; at 3,200.00 the next step is smooth.
- for six months the third party is bound by an attachment that has lost its effect. Served on 1 March 2027 and followed neither by an assignment nor by a declaration of interest, it ends with 1 March 2037, but this article frees the bank only after 1 September 2037.

## [Public/CivilProcedure](ItalianLaw/Public/CivilProcedure.lean)

- Normattiva shows the fourth paragraph of art. 7 and nos. 3-ter to 3-undecies as in force since 31 October 2025, and its note names 31 October 2026, but art. 32(3) of D.Lgs. 116/2017 now says 31 October 2027. Whoever reads art. 7 alone brings a claim of *usucapione* before a judge who is not competent until then: the same claim changes court between two consecutive days.
- the amounts of the enlargement cannot be put into the code. [DLGS:2017:116 art. 27] «al primo comma, la parola: […] e' sostituita dalla seguente:» orders "cinquemila" to become "trentamila", but D.Lgs. 149/2022 has meanwhile written "diecimila" there (and "venticinquemila" for "ventimila"). The replacement finds nothing and leaves the text as it is; a limit of thirty and fifty thousand euros needs a new act or a reading against the letter.
- [RD:1940:1443 art. 616] «sono ridotti della meta' anche i termini di cui agli articoli 165, 166, 171-bis e 171-ter» halves the fifteen, forty-five and fifty-five days of art. 171-bis, which are odd, and no rule says how to round. Half of 70 and half of 15 do not meet at half of 55 when both are rounded in the same direction for the judge's check.
- the text of [RD:1940:1443 art. 82] «nelle cause il cui valore non eccede lire un milione» was never brought up to date, because the amendment of 2011 replaces the words "euro 516,46", which are only the conversion of a million lire (at 1936.27 lire to the euro, a rate that this text does not give) and do not stand in the article. The consolidated text therefore still shows a limit less than half of the one meant.
- the cap ends in a cliff. With costs assessed at 3,000 euros, the loser of a claim of 1,100 euros owes 1,100, and the loser of a claim one cent higher owes 3,000.
- art. 480 sets a least time to comply and no greatest one. A creditor who grants ninety days or more has served a *precetto* that lapses before the time has run, unless an opposition suspends the ninety days ([RD:1940:1443 art. 481] «il termine rimane sospeso») or the court allows an earlier start.
- the protected pension of art. 545 has no counterpart there for wages attached at the employer's. By this article a wage earner is left with four fifths of any wage, however low, so that whoever earns more than a pensioner can be left with less. The limits of special laws, which the article keeps, are not modelled.
- the same wage is protected in two ways that cross. Taken from the employer one fifth is attachable; once it lies on the account, everything above three social allowances is. The creditor does better by waiting for payday exactly when the wage exceeds 15/4 of the allowance.

## [Public/CulturalGoods](ItalianLaw/Public/CulturalGoods.lean)

- with a regular notice the time of the region to propose and the time of the Ministry to leave it the pre-emption end on the same day, so a proposal made on its last day can only be answered that day. With a defective notice the Ministry has thirty days more. (Reading adopted: the days from the notice and from its receipt start alike.)
- paragraph 4 ties the ban on delivery and the suspension to the time of paragraph 1 alone. If the notice was omitted, late or incomplete, the State can still take the thing for the 180 days of paragraph 2, and the article does not say whether the ban and the suspension hold during that time. (Whether the contract is void is another question: `voidFor`.)

## [Public/DataAndTransparency](ItalianLaw/Public/DataAndTransparency.lean)

- the second sentence has lost its subject. Literally it is the processing that must be given by the parents, while it can only be the consent; the word is supplied here.
- the length of storage depends on the crime that the data will serve to prove, and neither article says how the provider is to know it. Reading adopted: whoever has to keep data for one of the two purposes has to keep them, thus all of them for 72 months, and the 24 months, 12 months and 30 days of the code only limit the use; [DLGS:2003:196 art. 132] «la periodica distruzione dei dati, decorsi i termini» then has nothing to destroy before.
- the fifteen days end before the time for an action. The action of [DLGS:2010:104 art. 116] «entro trenta giorni dalla conoscenza della determinazione impugnata» may still be brought by the opponent when the applicant has had the documents for two weeks.
- civic access has remedies like those of the older access, but not its rules on silence. Art. 5 gives no meaning to the silence of the administration, of the officer or of the ombudsman; after that of the administration it opens the review ([DLGS:2013:33 art. 5] «o di mancata risposta entro il termine»), for which it sets no limit. The thirty days of the action run [DLGS:2010:104 art. 116] «dalla formazione del silenzio», and art. 5 does not say when, or whether, a silence of the officer or the ombudsman is formed.
- the two paragraphs of art. 75 use different words. The benefit is lost when the declaration is [DPR:2000:445 art. 75] «non veritiera», the ban follows «La dichiarazione mendace». Reading adopted: the first is objective, the second needs knowledge of the falsehood; an honest mistake costs the benefit but not the two years. The other reading takes the two words for one, so that the ban follows every untruth (`knowingly := true`); the article does not define them.

## [Public/HealthConsent](ItalianLaw/Public/HealthConsent.lean)

- the cover follows the claim, not the fault. The policy of a doctor who goes on working but lets it end need not cover a claim made afterwards for an operation done while it ran; that of one who stops working for good must, for ten years. A new policy, concluded within ten years of the operation, must cover it again for claims made while that policy runs.
- the fund helps the patient of a doctor whose insurer left or failed, and one whose damage exceeds the sums of a policy that follows the decree, but not the patient of a doctor who never had a policy: that case is not on the list. (An institution in which the doctor worked answers all the same, `Debtor.basis`.) How the fund pays is left to a regulation that is not in the sources.

## [Public/Immigration](ItalianLaw/Public/Immigration.lean)

- the ninety days are as long as the life of the shortest permits. The renewal of a permit for three months given on 1 February 2027, for instance for seasonal work, had to be asked for by 31 January, the day before it was given.
- between the last day to ask and the first day of expulsion lie 150 days in which a request is late, and art. 5 attaches no consequence to the delay. Only in the first ninety is the permit still valid: who stays after its end without having asked may commit the offence of [DLGS:1998:286 art. 10-bis] «si trattiene nel territorio dello Stato, in violazione delle disposizioni del presente testo unico».
- the second sentence adds nothing. Read as it stands, a minimum of twice the allowance, it is always met by the general rule, since two children already make two halves.
- the expulsion may be over before the time to contest it is. The decree is [DLGS:1998:286 art. 13] «immediatamente esecutivo, anche se sottoposto a gravame o impugnativa», the forced removal waits for the confirmation within 96 hours (and for the leave of the criminal judge if there are proceedings), and the time for voluntary departure («entro un termine compreso tra 7 e 30 giorni») may also end before the twenty days of the appeal.
- brothers and sisters may be treated differently by the place of birth alone, and the child of the same parents becomes a citizen or not according to whether another State also gives its citizenship. The Italian rule depends on foreign law.
- with children the time allowed for the procedure is twice the waiting it follows, and up to three times as long. As the marriage must still exist [L:1992:91 art. 5] «al momento dell'adozione del decreto», the halving of the term gives much less than half: 36 months instead of 48, if the ordinary time for the procedure is used up.

## [Public/LocalGovernment](ItalianLaw/Public/LocalGovernment.lean)

- art. 37 of the code still shows numbers that no municipality has any more: for every population the number in force is lower than the printed one.
- a municipality of exactly 15,000 inhabitants falls between the two paragraphs of art. 47. The electoral rules have no such hole: [DLGS:2000:267 art. 71] «Nei comuni con popolazione sino a 15.000 abitanti» meets [DLGS:2000:267 art. 72] «Nei comuni con popolazione superiore a 15.000 abitanti».
- the bands of art. 47(5) leave out a population of exactly 10,000, and a provincial capital of exactly 100,000 inhabitants may have fewer *assessori* than one with a single inhabitant less.
- the bonus of art. 73(10) is not a whole number for five of the six sizes that a council can have above 15,000 inhabitants. Sixty per cent comes out even only for 40 seats; for 16, 24, 32, 36 and 48 the statute says neither to round up nor down, although it does so for the two thirds of small municipalities and for the provinces: [DLGS:2000:267 art. 75] «con arrotondamento all'unita' superiore qualora il numero dei consiglieri da attribuire al gruppo o ai gruppi contenga una cifra decimale superiore a 50 centesimi». The gap came with the cut of the councils: nearly all numbers of art. 37 were divisible by five. The seat in dispute decides nothing about the majority, but who sits.
- above 15,000 inhabitants the bonus can put a lower list first. After a second round nothing is asked of the mayor's lists: with 10 per cent of the votes they get 60 per cent of the seats, and lists with four times their votes get a third of their seats.
- the same lists do better when their candidate does worse. A mayor elected at once, with lists at 39 per cent, gets no bonus (*anatra zoppa*); had he been forced into a second round and won it, the bonus would be due.
- provinces may use the procedure ([DLGS:2000:267 art. 243-bis] «I comuni e le province per i quali […] sussistano squilibri strutturali del bilancio»), but above 60 per cent the table that sets the greatest duration speaks of municipalities only: a province finds no row there. What remains for it is the general frame of paragraph 5, «durata compresa tra quattro e venti anni».
- the plan may last [DLGS:2000:267 art. 243-bis] «tra quattro e venti anni», but its content must show the measures that cover the deficit «entro il periodo massimo di dieci anni» (paragraph 6(c)). For every municipality above 60 per cent the table allows a plan longer than the ten years of its content.

## [Public/Procurement](ItalianLaw/Public/Procurement.lean)

- with the amounts printed in the code, a central authority has no negotiated procedure for supplies and services. [DLGS:2023:36 art. 50] «di importo pari o superiore a 140.000 euro e fino alle soglie di cui all'articolo 14» is an empty range, because the threshold is the same 140,000 euros: from one cent to the next a ministry passes from an award without any comparison to a European tender. Two limits: the threshold can be reset without a change of the 140,000 of art. 50, and some supplies in the field of defence have the higher threshold (see `Buyer.central`).
- the standstill of 32 days no longer always covers the 30 days for a claim. The time for the claim is a procedural one: it stops in August and rolls over Saturdays and holidays; the standstill does neither. An award notified on 20 July 2026 can be challenged until 21 September, but the contract may be signed from 21 August. The same happens on ordinary days when the thirtieth is the Saturday before Easter: the claim is open until Tuesday 30 March 2027, the contract possible on the 29th.
- below the thresholds the administration has to sign while the award can still be challenged. Whatever the day, the time for a claim that starts with the notice of the award, on that day or later, does not end before the last day for signing.
- the provisional guarantee ends before it is needed. It secures the signing of the contract ([DLGS:2023:36 art. 106] «La garanzia copre la mancata aggiudicazione dopo la proposta di aggiudicazione e la mancata sottoscrizione del contratto»), but «La garanzia perde comunque efficacia alla scadenza del termine di trenta giorni dall'aggiudicazione», while above the thresholds, where the standstill applies, the contract cannot be signed before the 32nd day after the last notice of the award. By the letter it has then always lapsed before the winner can refuse to sign. The sentence stands in the paragraph on the release of the losers, and may be meant for them only; it does not say so.
- read by the letter, the guarantee falls when the discount passes 20 per cent, from 20 to 12 per cent of the price, and only at a discount of 30 per cent does it reach 30 per cent as the first rule would have asked: between 20 and 30 the more daring bid is secured less than by the rule for the prudent one.
- the ceiling of 50 per cent is no ceiling on the contract. Since it is applied to each change, the amounts alone never stop a series of them. What is left are the grounds of paragraph 1(b) and (c), needed for each change, and the sentence on evasion, if it is a ban.
- [DLGS:2023:36 art. 120] «in caso di piu' modifiche successive, il valore e' accertato sulla base del valore complessivo del contratto al netto delle successive modifiche» fixes the value of the contract, and does not say that the changes are added up. If they are not, every change is measured alone: what the sum allows this allows too, but it also lets a service contract of one million grow by eleven changes of nine per cent, 99 per cent in all (`literal_de_minimis_escapes`).

## [Public/PublicAgreements](ItalianLaw/Public/PublicAgreements.lean)

- the power to withdraw for new reasons of public interest is given against private parties, with an indemnity, but not against another administration, for which the act refers only to form, reasons, civil law and controls.

## [Public/PublicContractForm](ItalianLaw/Public/PublicContractForm.lean)

- a pending request for interim measures stops the signing above the thresholds and never below them.

## [Public/RoadCode](ItalianLaw/Public/RoadCode.lean)

- art. 142(12) counts only a repetition of the same paragraph. Whoever exceeds the limit twice by 50 km/h loses the licence for eight months at least; whoever does it first by 100 and then by 50 has a second suspension of only one to three months, although the earlier violation was graver.
- twice the minimum, the least for a rejected appeal to the prefect, is about what silence costs. For every band of art. 142 it lies between 2.50 euros below and one euro above what is collected without payment and without appeal, and before the court even the minimum remains possible. These are the lowest amounts: prefect and court may set more, up to the maximum, and costs are not counted.
- a driver above 1.5 g/l who refuses the test risks the same penalties, but the suspension may be six months instead of at least twelve.
- driving with alcohol up to 0.8 g/l costs the same at night, above it costs more. Art. 195(2-bis) does not name art. 186, and art. 186 itself raises only the criminal fine: [DLGS:1992:285 art. 186] «L'ammenda prevista dal comma 2 e' aumentata da un terzo alla meta' quando il reato e' commesso dopo le ore 22 e prima delle ore 7.» The first band is not a crime and has no «ammenda», nor has the zero tolerance of art. 186-bis. (A note below art. 186 still mentions 200 euros more at night; art. 6-bis(2) of D.L. 117/2007, on which it rests, was repealed in 2009.)
- the second of these sentences stands twice in the paragraph, the second time with a slip of the pen; the repetition has no effect of its own.
- points of merit also buy freedom from the short suspension. Two drivers lose five points each and then commit the same violation: the one who had 30 keeps the licence, the one who had 20 loses it for a week, because the test is the number of points and not the deduction.

## [Public/ThirdSector](ItalianLaw/Public/ThirdSector.lean)

- the same office, the same register and the same sixty days, but opposite effects of silence: for a body that asks without personality it is accepted, for founders whom the notary turned down it is refused.
- the limit is measured on the member organisations only, as read in `otherBodiesAdmitted`. An ODV whose members are natural persons, however many, can accept no body that is not an ODV, and one with a single ODV among its members cannot either; it has to take in two ODV first. The same holds for an APS.
