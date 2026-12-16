import Rule30.TagRelayApexBobbinWriteCheck

/-! On source 4 the first change is outside all five decoding taps.
On source 322 it changes only the last resident digit. The same next
message admits a second, independent change at its rear slot. -/
namespace Rule30.TagRelay.Apex.Bobbin.Write
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home.Sixteen (Nibble Ready phase)
open Fir (view)
open Routing.Op (LeftEq)
open Recurrent (toggle)
open ForwardLoom.Bobbin.Fifo (State)
set_option maxHeartbeats 2000000

def pick (c a : Bool) := if a then !c else c
def first (x : Row) (c a : Bool) :=
  if a then toggle (run x 17132) (site c) else run x 17132
def emit (x : Row) (c a : Bool) := run (first x c a) 420
def second (y : Row) (b : Bool) :=
  if b then edit y else run y 17132
def send (y : Row) (b : Bool) := run (second y b) 420

variable {x y : Row} {c : Bool}

theorem one (x : Row) (c a : Bool) (j : Int) :
    first x c a j≠run x 17132 j ↔ a=true ∧ j=site c := by
  cases a <;> simp [first,Recurrent.toggle_one]

theorem two (y : Row) (b : Bool) (j : Int) :
    second y b j≠run y 17132 j ↔ b=true ∧ j=179 := by
  cases b <;> simp [second,single]

theorem forward (g : Ready x (step.issue spins y) (sender c)) :
    Ready (emit x c true) y (pair (!c)) := by
  have r := received g
  have a : LeftEq (view (first x c true) 179) (Land.supply (carry spins y)) := by
    intro s l
    rw [view,first,if_pos rfl,toggle,if_neg (by unfold site;omega)]
    exact r.1 s l
  have e : toggle (view (run x 17132) 179) (0+↑(tap c))=view (first x c true) 179 := by
    funext s
    simp [toggle,view,first,site]
  have b := Recurrent.changed r.2 (tap c)
  rw [e] at b
  have d := Home.Sixteen.Ready.after (k:=spins) (y:=y) (received_edit (c:=c) a b)
  have h : Home.Sixteen.orbit (view (run (view (first x c true) 179) 260) (-109)) spins=
      emit x c true := by
    funext s
    rw [Home.Sixteen.orbit,Fir.view_run,Fir.view_run,Fir.view_run,←run_add,
      emit,view,view,view,spins]
    congr 1 <;> omega
  rwa [h,show phase (destination c) spins=pair (!c) by cases c <;> rfl] at d

theorem sent (g : Prepared x (sender c)) (a : Bool) :
    Prepared (emit x c a) (pair (pick c a)) := by
  cases a with
  | true => exact forward (launch g)
  | false =>
    rw [emit,first,if_neg (by decide),←run_add]
    have h := ready g 1
    cases c <;> exact h

theorem onward (g : Prepared y (pair c)) (b : Bool) :
    Prepared (send y b) (front (pick c b)) := by
  cases b with
  | true => exact (arrived g).2
  | false =>
    rw [send,second,if_neg (by decide),←run_add]
    exact (arrived g).1

def initial (c a : Bool) : State :=
  if c then ⟨0,[4]⟩ else ⟨4,[3,2,digit a]⟩

theorem source (g : Prepared x (sender c)) (a : Bool) :
    Wide.parse (first x c a)=initial c a := by
  cases a with
  | false =>
    have v := Wide.reading g (show sender c∈Wide.domain by cases c <;> decide) 0
    cases c <;> exact v
  | true =>
    rw [first,if_pos rfl,Wide.changed g]
    cases c <;> decide +kernel

theorem moved (g : Prepared y (pair c)) (b : Bool) :
    Wide.parse (second y b)=⟨0,[2,digit (pick c b)]⟩ ∧
    second y b 179=(!(pick c b)) := by
  have a := bits (launch g) 179 (by decide) (by decide)
  constructor
  · cases b with
    | false =>
      have v := Wide.reading g (show pair c∈Wide.domain by cases c <;> decide) 0
      cases c <;> exact v
    | true =>
      rw [second,if_pos rfl,edit,Wide.changed g]
      cases c <;> decide +kernel
  cases b with
  | false =>
    rw [second,if_neg (by decide),a]
    cases c <;> decide +kernel
  | true =>
    rw [second,if_pos rfl,edit,toggle,if_pos rfl,a]
    cases c <;> decide +kernel

/-- The rear slot becomes the head, then changes an actual stored result.
A second flip at the rear cancels the effect of the first intervention. -/
theorem cascade (g : Prepared x (sender c)) (a b : Bool) :
    let y := emit x c a
    let z := send y b
    let d := pick (pick c a) b
    Wide.parse (first x c a)=initial c a ∧
    Wide.parse (sample y 0)=⟨0,[2,digit (pick c a)]⟩ ∧
    sample y 0 179=(!(pick c a)) ∧
    Wide.parse (second y b)=⟨0,[2,digit d]⟩ ∧
    Wide.parse (sample z 0)=⟨0,[digit d,1]⟩ ∧
    sample z 0 201=d ∧ Wide.parse (sample z 1)=written d := by
  dsimp only
  have f := sent g a
  have h := onward f b
  have u := moved f false
  have v := moved f b
  have p : front (pick (pick c a) b)∈Wide.domain := by
    generalize pick (pick c a) b = s
    cases s <;> decide
  refine ⟨source g a,u.1,u.2,v.1,?_,(decision h).2.1,?_⟩
  · rw [Wide.reading h p]
    generalize pick (pick c a) b = s
    cases s <;> rfl
  rw [Wide.reading h p]
  generalize pick (pick c a) b = s
  cases s <;> rfl

theorem print (g : Prepared x 3) :
    Wide.parse (run x 17132)=⟨0,[4]⟩ ∧
    Wide.parse (toggle (run x 17132) 186)=⟨0,[4]⟩ ∧
    run x 17132 186=true ∧
    Prepared (run x visit) 11 ∧
    Prepared (run (toggle (run x 17132) 186) 420) 1 :=
  ⟨source (c:=true) g false,source (c:=true) g true,
    bits (launch g) 186 (by decide) (by decide),(generated g).2.2,
    sent (c:=true) g true⟩

end Rule30.TagRelay.Apex.Bobbin.Write
