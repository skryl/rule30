import Rule30.HiddenTileHollyApexResidueAlarm

/-! A common periodic exterior and an input-independent detector.
The control tape is compiled letter by letter and the terminal
release is generated on the unedited orbit. -/
namespace Rule30.TagRelay.Apex.Bank.Residue
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open HiddenTile.Ivy.Fifo (Word)
set_option maxRecDepth 6000

def pack : Word → Word → Word
  | [],v => false::v
  | b::u,v => true::b::pack u v

def parse : Word → Word × Word
  | true::b::w => let p := parse w; (b::p.1,p.2)
  | false::w => ([],w)
  | _ => ([],[])

theorem unpack (u v : Word) : parse (pack u v)=(u,v) := by
  induction u with
  | nil => rfl
  | cons b w ih => rw [pack,parse,ih]

def compile (w : Word) := program (parse w).1 (parse w).2
def encoding := Selvedge.Wide.encode (fun _ => 1) compile (fun _ => 5)
def input (u v : Word) := encoding.row (pack u v)
def padding (u v : Word) := Selvedge.Wide.adjust 1 (program u v)
def pinTime (u v : Word) := 40099*(u.length+v.length)+79637
def snapshot (u v : Word) := run (input u v) (pinTime u v)
def ringTime (u v : Word) := 40099*(u.length+v.length)+82315

theorem installed (u v : Word) :
    Ready (input u v) (Sequence.lay (program u v) (Selvedge.finish (padding u v))) 5 := by
  have z := Selvedge.Wide.encoded (fun _ => 1) compile (fun _ => 5) (pack u v)
  rw [show compile (pack u v)=program u v by rw [compile,unpack]] at z
  exact z

theorem bounds (u v : Word) : 101≤padding u v ∧ padding u v≤201 := by
  refine ⟨?_,(Selvedge.Wide.aligned 1 (program u v)).1⟩
  unfold padding Selvedge.Wide.adjust
  omega

theorem size (u v : Word) :
    (encoding.data (pack u v)).length≤25*(40099*(u.length+v.length)+80206)+853704 := by
  have h := Selvedge.Wide.bound (fun _ => 1) compile (fun _ => 5) (pack u v)
  rw [show compile (pack u v)=program u v by rw [compile,unpack],total] at h
  change (encoding.data (pack u v)).length≤_ at h
  omega

theorem generated (u v : Word) :
    branch (snapshot u v) (Selvedge.finish (padding u v))
      (accepts (weight u) (weight v)) := by
  have z := installed u v
  rw [program,Sequence.lay_append] at z
  have q := Sequence.send (cs:=before u v) z
  rw [computed] at q
  have e := contact (y:=Selvedge.finish (padding u v)) q
  rw [←run_add,decision,elapsed,Nat.add_assoc] at e
  exact e

theorem live (u v : Word) : run (input u v) (pinTime u v) 245=true ↔ exhausts u v := by
  rw [sourceResult,←(generated u v).site]
  rfl

theorem intrinsic (u v : Word) (t : Nat) :
    alarm (input u v) t ↔ t=ringTime u v ∧ exhausts u v := by
  obtain ⟨l,h⟩ := bounds u v
  rw [endOnly (installed u v) l h (fits u v),result,total,Nat.add_assoc]
  rfl

theorem detected (u v : Word) : (∃t,alarm (input u v) t) ↔ exhausts u v := by
  simp only [intrinsic,exists_eq_left]

/-- Separate, counterfactual experiment. Replace just site 245 at
the pin and then allow the receiver to run unedited. -/
theorem diagnostic (u v : Word) (p : Bool) (t : Nat) :
    alarm (Sextet.Pin.set (snapshot u v) p) (569+t) ↔ t=2109 ∧ p=true := by
  obtain ⟨l,h⟩ := bounds u v
  rw [alarm_shift,last (returns ((generated u v).force p)) l h,
    (by decide +kernel : ∀b,output b=5 ↔ b=true)]

end Rule30.TagRelay.Apex.Bank.Residue
