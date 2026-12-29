<div align="center">

# ⚖️ italian-law-lean

**What happens when you write the law of a country in a proof assistant?**

A research project exploring how to use law with [Lean 4](https://lean-lang.org), with Italian law as the subject.

149 modules · 2 246 theorems · 8 611 checked quotations · 205 153 acts in the catalogue

[Example](#a-rule-from-text-to-proof) · [How it works](#how-it-works) · [Results](#what-we-have-learned-so-far) · [Findings](#oddities-in-the-law) · [Try it](#try-it) · [Limits](#limits)

</div>

---

> [!IMPORTANT]
> This is research, not legal advice and not an official publication. It covers a small part of Italian law, and no
> lawyer has reviewed it. The authentic text is that of the *Gazzetta Ufficiale*.

## The idea

A statute is full of definitions, conditions, exceptions, time limits and sums. Lean is a language in which such things can be stated
exactly, computed, and reasoned about with proofs that a small kernel checks. This project brings the two together and asks:

- **Can a legal rule be written as a program** that stays faithful to the words of the article, exceptions included?
- **Can proofs tell us something about the law itself**, such as a gap, a contradiction or a cliff at a threshold?
- **Can such a model judge a document**, and find the clause that breaks the law?
- **Where does it end?** Which questions does the text leave to a court, and how should a formal model say "I do not know"?

## A rule, from text to proof

A shop is let for four quarterly payments of 62 500 euro. The tenant gives up the compensation for lost goodwill. Is that allowed?

Art. 79 of L. 392/1978 lets the parties depart from the law only for a yearly rent «superiore ad euro 250.000»:

```lean
def freeTerms (u : Use) (yearlyRent : NatCents) (historic : Bool) : Bool :=
  u != .dwelling && !historic && decide (euros 250000 < yearlyRent)
```

Four times 62 500 is exactly 250 000, and not more. So the waiver has no effect, and the tenant is owed 18 months of rent:

```lean
theorem not_a_large_lease : freeTerms .business (4 * euros 62500) false = false := by decide

theorem waiver_without_effect :
    goodwillOwed (freeTerms .business (4 * euros 62500) false) .business
      ⟨true, false, false, false⟩ .other false (some 0) = 18 := by decide
```

The case comes from [one of the tests](tests/diverse/Part2.lean), the rule from [`Civil/Leases`](ItalianLaw/Civil/Leases.lean).

## How it works

```mermaid
flowchart LR
    A["Official text<br/>(Normattiva)"] --> B["Rule in Lean<br/>with the words quoted"]
    B --> C["Theorems<br/>about the rule"]
    A -. "every quotation<br/>is looked up" .-> B
    D["Agreement or<br/>procedure"] --> E["Facts in Lean"]
    B --> E
    E --> F["legal · illegal ·<br/>the text does not decide"]
```

Four principles hold it together:

1. **Only the text.** Every definition cites its article and quotes the words it formalizes. No case law, no doctrine, no memory.
2. **Quotations are checked.** A script looks up each one in the official text and rejects wording that is no longer in force.
3. **Silence stays silence.** Where the text is open, the answer is `none`. What a court must weigh, such as good faith, is an input.
4. **Choices are visible.** Look for `Reading adopted`, `Not modelled` and `LEFT OUT` in the modules.

The project has three layers of very different depth:

| Layer | Covers | What Lean checks |
| :--- | :--- | :--- |
| 📚 **Catalogue** | all 205 153 acts in Normattiva, from 1861 on | each entry is well formed, and the counts by year and status |
| 🔗 **Citations** | references from one act to another | that a cited act does not exist under that kind, date and number |
| ⚖️ **Rules** | selected rules of the Constitution, the codes and the main statutes | what the rules imply |

Only the third says what the law *means*. It quotes about 2 965 of the 468 265 articles in force.

## What we have learned so far

We wrote fictional contracts and internal procedures, half of them illegal, and judged them blind against the rules: the writers did not
see the rules, and the matchers did not see the answers. Three of these tests tell most of the story:

| Blind test | Illegal ones caught | Legal ones cleared | Wrong verdicts |
| :--- | :---: | :---: | :---: |
| Investment banks, **before** their rules were written | 6 of 50 | 4 of 50 | 0 |
| Investment banks, **after**, on 60 new procedures | **25 of 30** | 24 of 30 | 0 |
| Every field of law, with complex faults | **22 of 50** | 8 of 50 | 0 |

- **The limit is coverage.** In these tests what the model lacked was mostly a rule. The first test of all had two wrong verdicts.
- **Finding a fault is easier than clearing a document.** One broken rule proves a document illegal. To call it legal, every clause needs a
  rule, and most of the "legal" verdicts needed a fact or a judgement from the matcher.
- **A proof does not make a rule right.** Second readings found invented rules and missed exceptions in nearly all modules they
  covered, with every proof in order. Reading the text again matters as much as proving.
- **The general rule is a trap.** A special act often displaces it, so a model must know what it does not cover.

All the scores, strict counts included, are in [tests/README.md](tests/README.md).

## Oddities in the law

Stating a rule exactly shows where it bends. [FINDINGS.md](FINDINGS.md) lists 321 results of this kind, each with its theorem or comment. A few:

| | |
| :--- | :--- |
| 📅 **One day late** | The decree lowering legal interest for 2025 to 2 % came out a day after the last day art. 1284 c.c. allows. By the letter the rate stays at 2.5 %. (`Civil/Interest`) |
| 📉 **Earn more, have less** | At 15 000 euro of income, an employee without other credits who earns one euro more has 129 euro less. (`Tax/PersonalIncomeTax`) |
| 👶 **Two fathers** | After a six-month consensual separation, a child can have two presumed fathers. After twelve months it cannot. (`Family/Parenthood`) |
| ⏳ **A notice that defeats itself** | A *precetto* that grants the debtor ninety days or more lapses before it can be enforced, unless an opposition suspends the time or the court allows an earlier start. (`Public/CivilProcedure`) |

**Citations that lead nowhere.** Of 220 031 different citations between acts, 3 589 name an act that the catalogue does not have under that
kind, date and number. The Military Code cites a decree of 2020 that is of 2002, and L. 400/1988 is cited 26 times as a law of
1998. The slip can be the legislator's or can come from the transcription; only the *Gazzetta Ufficiale* tells which. The patterns were
tuned on samples, so single false reports may remain. The list is in [results/citations.tsv](results/citations.tsv).

## Try it

You need [Lean](https://lean-lang.org) (the version is in `lean-toolchain`) and Python 3. There are no other dependencies.

```bash
lake build                                   # check every proof
lake exe italian-law find 1990 241           # an act by year and number
lake exe italian-law search codice consumo   # acts by words of the title
python3 -I scripts/check_agreements.py       # the scores of the blind tests
python3 -I scripts/audit.py --axioms         # no gaps in proofs, quotations correct
python3 -m unittest discover tests           # tests of the scripts
```

<details>
<summary><b>Renew the sources</b> (needs the network, about an hour, 1 GB in <code>.cache/</code>)</summary>

```bash
python3 -I scripts/fetch_catalogue.py && python3 -I scripts/generate_catalogue.py
python3 -I scripts/fetch_texts.py collections   # then `exports`, see its help
python3 -I scripts/citations.py ARCHIVE.zip .cache/citations/NAME.jsonl   # for each archive in .cache/bulk/
python3 -I scripts/generate_findings.py && python3 -I scripts/module_table.py
python3 -I scripts/check_quotes.py --update     # shows which quotations a change of the law broke
```

</details>

## Explore the rules

| Folder | Modules | Subject |
| :--- | ---: | :--- |
| [`Constitution`](ItalianLaw/Constitution) | 3 | majorities, Parliament, law-making |
| [`Civil`](ItalianLaw/Civil) | 32 | contracts, property, leases, securities, claims |
| [`Family`](ItalianLaw/Family) | 12 | marriage, cohabitation, children, inheritance |
| [`Criminal`](ItalianLaw/Criminal) | 7 | offences, punishment, procedure |
| [`Tax`](ItalianLaw/Tax) | 9 | income, VAT, inheritance, penalties |
| [`Business`](ItalianLaw/Business) | 49 | companies, insolvency, consumers, banks and investment |
| [`Labour`](ItalianLaw/Labour) | 15 | contracts, dismissal, leave, unions, whistleblowing |
| [`Public`](ItalianLaw/Public) | 22 | administration, courts, procurement, immigration, data |

<details>
<summary><b>All the modules</b>, with theorems, quotations and findings</summary>

<!-- modules -->
| Module | Subject | Theorems | Quotations | Findings |
| :--- | :--- | ---: | ---: | ---: |
| [`Constitution/LawMaking`](ItalianLaw/Constitution/LawMaking.lean) | Making and unmaking of laws | 8 | 12 | 0 |
| [`Constitution/Majorities`](ItalianLaw/Constitution/Majorities.lean) | Majorities, referendums and constitutional revision | 9 | 12 | 0 |
| [`Constitution/Parliament`](ItalianLaw/Constitution/Parliament.lean) | Composition of Parliament | 6 | 14 | 0 |
| [`Civil/Associations`](ItalianLaw/Civil/Associations.lean) | Associations, foundations and committees | 15 | 48 | 0 |
| [`Civil/Breach`](ItalianLaw/Civil/Breach.lean) | Breach, damages, termination, hardship, lesion | 14 | 32 | 2 |
| [`Civil/Brokerage`](ItalianLaw/Civil/Brokerage.lean) | Brokerage: registration, commission, duties and incompatibilities of the mediator | 9 | 36 | 2 |
| [`Civil/Carriage`](ItalianLaw/Civil/Carriage.lean) | Carriage of persons and goods | 15 | 41 | 0 |
| [`Civil/CashPayments`](ItalianLaw/Civil/CashPayments.lean) | Limits on cash | 12 | 41 | 3 |
| [`Civil/Claims`](ItalianLaw/Civil/Claims.lean) | Claims and debts that change hands | 13 | 48 | 3 |
| [`Civil/CoOwnership`](ItalianLaw/Civil/CoOwnership.lean) | Simple co-ownership (*comunione*) | 2 | 15 | 0 |
| [`Civil/Condominium`](ItalianLaw/Civil/Condominium.lean) | Condominium | 12 | 96 | 4 |
| [`Civil/Contract`](ItalianLaw/Civil/Contract.lean) | Contracts in general | 19 | 43 | 3 |
| [`Civil/ContractForm`](ItalianLaw/Civil/ContractForm.lean) | Contracts in general: standard terms, cause, object, form, conditions, effects | 21 | 62 | 0 |
| [`Civil/Deposit`](ItalianLaw/Civil/Deposit.lean) | Deposit: the general contract, things brought to a hotel, general warehouses | 15 | 52 | 1 |
| [`Civil/FairPay`](ItalianLaw/Civil/FairPay.lean) | Fair pay of professionals (*equo compenso*) | 14 | 34 | 1 |
| [`Civil/FarmLeases`](ItalianLaw/Civil/FarmLeases.lean) | Leases of farm land (*affitto di fondi rustici*) | 13 | 84 | 4 |
| [`Civil/FarmPreemption`](ItalianLaw/Civil/FarmPreemption.lean) | Pre-emption on farm land (*prelazione agraria*) | 5 | 27 | 1 |
| [`Civil/FinancialCollateral`](ItalianLaw/Civil/FinancialCollateral.lean) | Financial collateral | 13 | 69 | 0 |
| [`Civil/Insurance`](ItalianLaw/Civil/Insurance.lean) | Insurance contracts: the Civil Code | 15 | 67 | 3 |
| [`Civil/Interest`](ItalianLaw/Civil/Interest.lean) | Interest on money debts | 26 | 55 | 4 |
| [`Civil/Leases`](ItalianLaw/Civil/Leases.lean) | Leases | 27 | 133 | 7 |
| [`Civil/LifeInsurance`](ItalianLaw/Civil/LifeInsurance.lean) | Life insurance | 2 | 12 | 0 |
| [`Civil/Limitation`](ItalianLaw/Civil/Limitation.lean) | Limitation, forfeiture and acquisition by possession | 20 | 61 | 3 |
| [`Civil/Loan`](ItalianLaw/Civil/Loan.lean) | Loan for use, loan of money, and usury | 12 | 29 | 2 |
| [`Civil/LoanForUse`](ItalianLaw/Civil/LoanForUse.lean) | Loan for use: validity, form and remedies, and the ban on lending weapons | 11 | 28 | 0 |
| [`Civil/Professions`](ItalianLaw/Civil/Professions.lean) | Intellectual professions | 8 | 25 | 0 |
| [`Civil/RealEstate`](ItalianLaw/Civil/RealEstate.lean) | Deeds about land and buildings | 18 | 86 | 6 |
| [`Civil/RealRights`](ItalianLaw/Civil/RealRights.lean) | Superficies, emphyteusis, usufruct, use and habitation | 10 | 77 | 2 |
| [`Civil/Representation`](ItalianLaw/Civil/Representation.lean) | Representation: power of attorney, conflict of interests, ratification, contract for a person to be named | 13 | 37 | 1 |
| [`Civil/Sale`](ItalianLaw/Civil/Sale.lean) | Sale | 38 | 107 | 4 |
| [`Civil/Security`](ItalianLaw/Civil/Security.lean) | Suretyship, pledge, mortgage, antichresis and the forfeiture pact | 21 | 127 | 1 |
| [`Civil/Servitudes`](ItalianLaw/Civil/Servitudes.lean) | Servitudes between plots of land (*servitù prediali*) | 8 | 60 | 1 |
| [`Civil/Settlement`](ItalianLaw/Civil/Settlement.lean) | Settlement of disputes and agreements about limitation | 8 | 22 | 0 |
| [`Civil/Tort`](ItalianLaw/Civil/Tort.lean) | Liability in tort | 13 | 29 | 2 |
| [`Civil/Works`](ItalianLaw/Civil/Works.lean) | Contract for works and contract with a self-employed worker | 12 | 49 | 1 |
| [`Family/ActsForOthers`](ItalianLaw/Family/ActsForOthers.lean) | Acts for minors and for adults under protection | 16 | 81 | 0 |
| [`Family/CohabitationContracts`](ItalianLaw/Family/CohabitationContracts.lean) | Cohabitation contracts | 9 | 22 | 3 |
| [`Family/ForcedHeirship`](ItalianLaw/Family/ForcedHeirship.lean) | Forced heirship | 22 | 20 | 4 |
| [`Family/Gifts`](ItalianLaw/Family/Gifts.lean) | Gifts | 15 | 59 | 0 |
| [`Family/IntestateSuccession`](ItalianLaw/Family/IntestateSuccession.lean) | Intestate succession | 32 | 33 | 5 |
| [`Family/Kinship`](ItalianLaw/Family/Kinship.lean) | Kinship and affinity | 24 | 8 | 0 |
| [`Family/Marriage`](ItalianLaw/Family/Marriage.lean) | Marriage | 24 | 51 | 6 |
| [`Family/Parenthood`](ItalianLaw/Family/Parenthood.lean) | Parenthood, minors, support | 17 | 43 | 4 |
| [`Family/PromiseOfMarriage`](ItalianLaw/Family/PromiseOfMarriage.lean) | Promise of marriage | 6 | 8 | 0 |
| [`Family/PropertyRegime`](ItalianLaw/Family/PropertyRegime.lean) | Agreements between spouses on their property | 11 | 58 | 1 |
| [`Family/SeparationAgreements`](ItalianLaw/Family/SeparationAgreements.lean) | Agreements on separation, divorce, children and support | 12 | 61 | 1 |
| [`Family/SuccessionAgreements`](ItalianLaw/Family/SuccessionAgreements.lean) | Agreements about successions | 16 | 67 | 0 |
| [`Criminal/Drugs`](ItalianLaw/Criminal/Drugs.lean) | Drug offences | 15 | 14 | 5 |
| [`Criminal/Extinction`](ItalianLaw/Criminal/Extinction.lean) | Extinction: limitation, time limits of appeals, conditional suspension | 18 | 41 | 2 |
| [`Criminal/ForbiddenAgreements`](ItalianLaw/Criminal/ForbiddenAgreements.lean) | Agreements that are a crime, and bets | 8 | 44 | 1 |
| [`Criminal/Liability`](ItalianLaw/Criminal/Liability.lean) | Criminal liability | 24 | 30 | 3 |
| [`Criminal/Offences`](ItalianLaw/Criminal/Offences.lean) | A table of offences: statutory penalties and the limitation that follows from them | 13 | 64 | 4 |
| [`Criminal/Procedure`](ItalianLaw/Criminal/Procedure.lean) | Criminal procedure: courts, time limits, custody before judgment, special proceedings | 19 | 41 | 2 |
| [`Criminal/Punishment`](ItalianLaw/Criminal/Punishment.lean) | Penalties: kinds, limits, circumstances, recidivism, conversion | 27 | 37 | 3 |
| [`Tax/Codes`](ItalianLaw/Tax/Codes.lean) | The tax codes: which act governs a day or a tax period | 13 | 23 | 2 |
| [`Tax/CorporateTax`](ItalianLaw/Tax/CorporateTax.lean) | Corporate income tax (IRES) | 21 | 24 | 1 |
| [`Tax/FinancialReporting`](ItalianLaw/Tax/FinancialReporting.lean) | Clients' data owed by banks and financial operators to the tax authorities | 15 | 51 | 1 |
| [`Tax/InheritanceAndGift`](ItalianLaw/Tax/InheritanceAndGift.lean) | Tax on inheritances and gifts | 16 | 16 | 4 |
| [`Tax/InvestmentIncome`](ItalianLaw/Tax/InvestmentIncome.lean) | Substitute tax on gains, what banks do for it, and the assets of a deceased client | 17 | 77 | 2 |
| [`Tax/Penalties`](ItalianLaw/Tax/Penalties.lean) | Tax penalties and tax offences | 21 | 31 | 10 |
| [`Tax/PersonalIncomeTax`](ItalianLaw/Tax/PersonalIncomeTax.lean) | Personal income tax (IRPEF) | 45 | 37 | 13 |
| [`Tax/TaxPacts`](ItalianLaw/Tax/TaxPacts.lean) | Agreements about who bears a tax | 11 | 31 | 0 |
| [`Tax/ValueAddedTax`](ItalianLaw/Tax/ValueAddedTax.lean) | Value added tax (IVA) | 17 | 24 | 4 |
| [`Business/Agency`](ItalianLaw/Business/Agency.lean) | Mandate, agency, mediation and franchising | 14 | 84 | 0 |
| [`Business/AntiLaunderingPenalties`](ItalianLaw/Business/AntiLaunderingPenalties.lean) | Crimes and fines for breaches of the rules against money laundering | 8 | 52 | 2 |
| [`Business/AssetFreezes`](ItalianLaw/Business/AssetFreezes.lean) | Frozen funds and economic resources | 9 | 39 | 3 |
| [`Business/BankContracts`](ItalianLaw/Business/BankContracts.lean) | Contracts with banks | 8 | 80 | 0 |
| [`Business/BankOperations`](ItalianLaw/Business/BankOperations.lean) | Bank contracts of the Civil Code | 1 | 20 | 0 |
| [`Business/BusinessTransfer`](ItalianLaw/Business/BusinessTransfer.lean) | Transfer of a business: sale, usufruct and lease | 11 | 42 | 2 |
| [`Business/CommercialPractices`](ItalianLaw/Business/CommercialPractices.lean) | Unfair commercial practices | 6 | 85 | 0 |
| [`Business/Companies`](ItalianLaw/Business/Companies.lean) | Capital of the *società per azioni* and the *società a responsabilità limitata* | 29 | 47 | 4 |
| [`Business/Consortia`](ItalianLaw/Business/Consortia.lean) | Consortia and network contracts | 9 | 50 | 1 |
| [`Business/ConsumerCredit`](ItalianLaw/Business/ConsumerCredit.lean) | Credit to consumers | 10 | 78 | 0 |
| [`Business/Consumers`](ItalianLaw/Business/Consumers.lean) | Contracts between consumers and professionals | 29 | 142 | 4 |
| [`Business/Cooperatives`](ItalianLaw/Business/Cooperatives.lean) | Cooperatives and their working members | 12 | 108 | 1 |
| [`Business/Copyright`](ItalianLaw/Business/Copyright.lean) | Copyright in contracts | 8 | 82 | 4 |
| [`Business/CorporateLiability`](ItalianLaw/Business/CorporateLiability.lean) | Liability of entities for crimes | 24 | 44 | 6 |
| [`Business/CustodyOfSecurities`](ItalianLaw/Business/CustodyOfSecurities.lean) | Securities in administration, their transfer to another bank, and the rest of the bank contracts | 10 | 43 | 0 |
| [`Business/CustomerDueDiligence`](ItalianLaw/Business/CustomerDueDiligence.lean) | Customer due diligence against money laundering | 17 | 74 | 0 |
| [`Business/DistanceFinancialServices`](ItalianLaw/Business/DistanceFinancialServices.lean) | Financial services sold to consumers at a distance | 14 | 94 | 0 |
| [`Business/DormantAccounts`](ItalianLaw/Business/DormantAccounts.lean) | Dormant accounts | 16 | 39 | 0 |
| [`Business/EnhancedDueDiligence`](ItalianLaw/Business/EnhancedDueDiligence.lean) | Customer due diligence: less care, more care, third parties, the client's part | 7 | 80 | 0 |
| [`Business/Finance`](ItalianLaw/Business/Finance.lean) | Listed companies, bank deposits, interest, market abuse | 27 | 49 | 6 |
| [`Business/FinancialAdvisers`](ItalianLaw/Business/FinancialAdvisers.lean) | Financial advisers and off-premises offers | 20 | 88 | 2 |
| [`Business/IndustrialProperty`](ItalianLaw/Business/IndustrialProperty.lean) | Industrial property: marks, inventions and trade secrets in contracts | 10 | 59 | 0 |
| [`Business/InsideInformation`](ItalianLaw/Business/InsideInformation.lean) | Inside information and market manipulation | 10 | 55 | 1 |
| [`Business/Insolvency`](ItalianLaw/Business/Insolvency.lean) | Crisis and insolvency of enterprises | 32 | 41 | 4 |
| [`Business/InsuranceContracts`](ItalianLaw/Business/InsuranceContracts.lean) | Insurance contracts: the insurance code | 8 | 76 | 0 |
| [`Business/InsuranceDistribution`](ItalianLaw/Business/InsuranceDistribution.lean) | Distribution of insurance: who may sell, and how | 17 | 200 | 0 |
| [`Business/InternalReports`](ItalianLaw/Business/InternalReports.lean) | Reports of breaches inside banks and investment firms | 12 | 44 | 3 |
| [`Business/InvestmentContracts`](ItalianLaw/Business/InvestmentContracts.lean) | Contracts for investment services | 12 | 59 | 2 |
| [`Business/InvestmentFunds`](ItalianLaw/Business/InvestmentFunds.lean) | Investment funds: managers, fund rules, marketing, depositary | 24 | 227 | 0 |
| [`Business/InvestmentServices`](ItalianLaw/Business/InvestmentServices.lean) | Investment services: conduct, clients' assets, sanctions | 11 | 70 | 3 |
| [`Business/LendingFunds`](ItalianLaw/Business/LendingFunds.lean) | Investment funds that lend | 10 | 27 | 0 |
| [`Business/Meetings`](ItalianLaw/Business/Meetings.lean) | Meetings of members, rights of minorities, auditors | 23 | 43 | 6 |
| [`Business/Months`](ItalianLaw/Business/Months.lean) | Month arithmetic: a longer time limit never ends earlier | 20 | 0 | 0 |
| [`Business/NonCompetition`](ItalianLaw/Business/NonCompetition.lean) | Pacts of non-competition | 8 | 28 | 3 |
| [`Business/OncologicalOblivion`](ItalianLaw/Business/OncologicalOblivion.lean) | The oncological right to be forgotten | 8 | 21 | 0 |
| [`Business/PackageTravel`](ItalianLaw/Business/PackageTravel.lean) | Package travel | 10 | 83 | 1 |
| [`Business/Partnerships`](ItalianLaw/Business/Partnerships.lean) | Partnerships: *società semplice*, *in nome collettivo*, *in accomandita semplice* | 13 | 96 | 0 |
| [`Business/PaymentServices`](ItalianLaw/Business/PaymentServices.lean) | Payment services: rights and duties of user and provider | 15 | 87 | 1 |
| [`Business/PensionFunds`](ItalianLaw/Business/PensionFunds.lean) | Supplementary pensions: joining, contributions, benefits, advances, transfer | 14 | 47 | 0 |
| [`Business/RoadHaulage`](ItalianLaw/Business/RoadHaulage.lean) | Carriage of goods by road for others | 12 | 60 | 2 |
| [`Business/SecuritiesAccounts`](ItalianLaw/Business/SecuritiesAccounts.lean) | Dematerialised securities and the accounts of the intermediaries | 10 | 83 | 2 |
| [`Business/SecuritiesOffers`](ItalianLaw/Business/SecuritiesOffers.lean) | Offers of securities and other financial products to the public | 16 | 88 | 1 |
| [`Business/ShareholderAgreements`](ItalianLaw/Business/ShareholderAgreements.lean) | Agreements between shareholders, shares, quotas, and limits to their transfer | 13 | 85 | 2 |
| [`Business/ShareholderProxies`](ItalianLaw/Business/ShareholderProxies.lean) | Proxies for the meeting of a company, and their solicitation | 14 | 84 | 3 |
| [`Business/SupplyChains`](ItalianLaw/Business/SupplyChains.lean) | Supply of food, and subcontracted supply | 19 | 92 | 3 |
| [`Business/SuspiciousTransactions`](ItalianLaw/Business/SuspiciousTransactions.lean) | Records, reports of suspicious operations, silence and abstention | 10 | 89 | 0 |
| [`Business/TakeoverBids`](ItalianLaw/Business/TakeoverBids.lean) | Conduct of a takeover bid | 10 | 99 | 2 |
| [`Business/Timeshare`](ItalianLaw/Business/Timeshare.lean) | Timeshare, long-term holiday products, resale and exchange | 13 | 49 | 3 |
| [`Business/Utilities`](ItalianLaw/Business/Utilities.lean) | Contracts for telephone, internet and television, and for electricity | 12 | 78 | 1 |
| [`Labour/Contracts`](ItalianLaw/Labour/Contracts.lean) | Contracts of employment | 27 | 72 | 6 |
| [`Labour/Dismissal`](ItalianLaw/Labour/Dismissal.lean) | Dismissal | 24 | 84 | 5 |
| [`Labour/DomesticWork`](ItalianLaw/Labour/DomesticWork.lean) | Domestic work | 11 | 58 | 2 |
| [`Labour/IndependentWork`](ItalianLaw/Labour/IndependentWork.lean) | Self-employed workers, agile work, coordinated work and platforms | 16 | 72 | 3 |
| [`Labour/Internships`](ItalianLaw/Labour/Internships.lean) | Internships | 9 | 36 | 2 |
| [`Labour/LabourSupply`](ItalianLaw/Labour/LabourSupply.lean) | Supply of labour, contracting out and secondment | 15 | 75 | 3 |
| [`Labour/ParentsAndLeave`](ItalianLaw/Labour/ParentsAndLeave.lean) | Maternity, paternity and parental leave | 17 | 43 | 3 |
| [`Labour/PartTime`](ItalianLaw/Labour/PartTime.lean) | Part time, and fixed terms with rules of their own | 19 | 68 | 3 |
| [`Labour/SocialSecurity`](ItalianLaw/Labour/SocialSecurity.lean) | Unemployment benefit, wage guarantee fund, accidents at work, safety thresholds | 27 | 52 | 4 |
| [`Labour/SportsWork`](ItalianLaw/Labour/SportsWork.lean) | Sports work, sports agents, advertising for gambling | 13 | 87 | 1 |
| [`Labour/Trial`](ItalianLaw/Labour/Trial.lean) | Clauses of a contract of employment | 11 | 54 | 1 |
| [`Labour/UnionRights`](ItalianLaw/Labour/UnionRights.lean) | Union rights, strikes in essential services, company-level agreements | 17 | 75 | 1 |
| [`Labour/WhistleblowerProtection`](ItalianLaw/Labour/WhistleblowerProtection.lean) | Protection of persons who report breaches | 4 | 53 | 0 |
| [`Labour/Whistleblowing`](ItalianLaw/Labour/Whistleblowing.lean) | Reports of breaches by persons at work (whistleblowing) | 15 | 84 | 2 |
| [`Labour/WorkingTime`](ItalianLaw/Labour/WorkingTime.lean) | Working time | 27 | 47 | 5 |
| [`Public/AdministrativeJustice`](ItalianLaw/Public/AdministrativeJustice.lean) | Administrative justice: actions, time limits, special procedures | 16 | 38 | 3 |
| [`Public/AdministrativeProcedure`](ItalianLaw/Public/AdministrativeProcedure.lean) | Administrative procedure | 17 | 50 | 6 |
| [`Public/Arbitration`](ItalianLaw/Public/Arbitration.lean) | Arbitration agreements and clauses on the competent court | 15 | 95 | 1 |
| [`Public/AttachmentOfClaims`](ItalianLaw/Public/AttachmentOfClaims.lean) | Attachment in the hands of a third party | 12 | 41 | 2 |
| [`Public/CivilProcedure`](ItalianLaw/Public/CivilProcedure.lean) | Civil procedure: competence by value, time limits, costs, attachment | 31 | 59 | 8 |
| [`Public/CulturalGoods`](ItalianLaw/Public/CulturalGoods.lean) | Transfer of cultural goods | 12 | 58 | 2 |
| [`Public/DataAndTransparency`](ItalianLaw/Public/DataAndTransparency.lean) | Personal data, civic access and self-certification | 15 | 52 | 5 |
| [`Public/Days`](ItalianLaw/Public/Days.lean) | Day arithmetic: adding days and reading the calendar agree | 13 | 4 | 0 |
| [`Public/ForeignLaw`](ItalianLaw/Public/ForeignLaw.lean) | Contracts and torts with a foreign element: which court, which law | 9 | 61 | 0 |
| [`Public/HealthConsent`](ItalianLaw/Public/HealthConsent.lean) | Consent to medical treatment, advance directives, and liability and insurance in health care | 9 | 74 | 2 |
| [`Public/Immigration`](ItalianLaw/Public/Immigration.lean) | Immigration and citizenship | 22 | 60 | 6 |
| [`Public/LocalGovernment`](ItalianLaw/Public/LocalGovernment.lean) | Municipalities: councils, elections, terms of office, dissolution, distress | 46 | 46 | 8 |
| [`Public/Mediation`](ItalianLaw/Public/Mediation.lean) | Mediation in civil and commercial disputes | 14 | 84 | 0 |
| [`Public/PersonalData`](ItalianLaw/Public/PersonalData.lean) | Personal data of clients: consent, crimes, limits of rights, advertising, traffic data | 11 | 86 | 0 |
| [`Public/Procurement`](ItalianLaw/Public/Procurement.lean) | Public contracts | 22 | 59 | 7 |
| [`Public/PublicAgreements`](ItalianLaw/Public/PublicAgreements.lean) | Agreements of public bodies | 8 | 39 | 1 |
| [`Public/PublicContractForm`](ItalianLaw/Public/PublicContractForm.lean) | Form, award, guarantees and changes of public contracts | 10 | 68 | 1 |
| [`Public/RoadCode`](ItalianLaw/Public/RoadCode.lean) | Road code: speed, alcohol, points, payment and appeals | 23 | 74 | 6 |
| [`Public/SpecialArbitration`](ItalianLaw/Public/SpecialArbitration.lean) | Arbitration of company and labour disputes, and foreign awards | 3 | 27 | 0 |
| [`Public/ThePerson`](ItalianLaw/Public/ThePerson.lean) | Agreements on body, name and image | 10 | 35 | 0 |
| [`Public/ThirdSector`](ItalianLaw/Public/ThirdSector.lean) | The third sector and social enterprises | 13 | 126 | 2 |
| [`Public/ThirdSectorConduct`](ItalianLaw/Public/ThirdSectorConduct.lean) | The third sector: volunteers, workers, profits, assets | 7 | 59 | 0 |
| **All** | | **2246** | **8611** | **321** |
<!-- /modules -->

</details>

To add a module, start with [CONTRIBUTING.md](CONTRIBUTING.md).

## Limits

- **Coverage.** Regional law, European Union law, case law and the rules of authorities such as Consob and the Bank of Italy are not
  included, though they decide much in practice.
- **One reader.** Rules, test documents and verdicts were all written by one language model, and nearly every module was read a second time by
  another instance of it. An error that they share would not show, and the tests measure coverage better than correctness.
- **Faithfulness cannot be proved.** Lean checks what follows from a definition, not that the definition says what the article says.
- **The law moves.** The texts are those in force on the day of download.

<details>
<summary><b>Known limits of the source</b></summary>

- Normattiva states a publication date before the date of issue for 1 156 acts, most of them of the 1860s
  with placeholder dates in the 1700s. The catalogue keeps what the source says and counts them.
- For some articles changed by "replace the words" amendments, Normattiva prints the old words and gives the
  new ones only in the notes: the penalties of artt. 625, 628 and 646 c.p. for example. The modules follow
  the notes and say so. The quotation check cannot notice such a case by itself.
- A few acts are missing from the text exports, among them L. 454/1998. In the archive of royal decrees 59 very
  large acts have lost their beginning; the 8 of them still in force could not be scanned for citations.
- "Repealed" is Normattiva's class for a whole act. Acts that have run out (a budget of a past year, a
  decree-law that lapsed) often stand as not repealed.
- Normattiva gives the present wording of some articles only until 31 December 2026, so these rules must be read again
  after that day: limitation of electricity, gas and water bills (L. 205/2017 art. 1(4)), L. 145/2018 art. 1(445), lease
  charges (L. 392/1978 art. 9), cash paid by tourists (D.L. 16/2012 art. 3), internships (L. 234/2021 art. 1(720-726)) and the
  minimum sums of motor insurance.

</details>

## Licence

Code: Apache 2.0, see [LICENSE](LICENSE). The texts in `sources/` and the titles in the catalogue come from
[Normattiva](https://www.normattiva.it) (Istituto Poligrafico e Zecca dello Stato); official texts of the State are not protected by
copyright (art. 5 L. 633/1941).
