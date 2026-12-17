import Rule30.BobbinWheelPort

/-! Every sufficiently late sweep of the installed moving queue starts
another computation. The observer needs the preceding queue length
for the address of the next target. It does not have to count highs. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Wheel
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Maps Port)
open Alphabet (Mark Page atom enc)
open Tally (Index total marked clean patch)
set_option Elab.async false
set_option maxRecDepth 12000


def prefixLength (n d : Nat) (u : Word) := u.length/5-(scale n*extent d+scale n)

theorem measure (n d : Nat) (v : Page) :
    prefixLength n d (page n d v)=v.length := by
  rw [prefixLength,page,bank,List.length_append,List.length_append,Alphabet.size,strip,size,length]
  omega

variable (f : Word → Bool) (x : Word) (v : Tape)

theorem stage (e : f x=false) (n : Nat) :
    let j := atSweep f x v n
    let y := state v n
    phase j=4 ∧ line source (seed f x v) j=page n v.length y ∧
      Tally.writes (seed f x v) j (positions y) (digits y) := by
  have g := installed f x v e n
  dsimp only at g
  rw [Nat.zero_add] at g
  exact g

theorem calendar (n : Nat) :
    atSweep f x v (n+1)=atSweep f x v n+(page n v.length (state v n)).length := by
  unfold atSweep
  rw [date,Nat.zero_add]
  rfl

theorem lens (e : f x=false) (n : Nat) :
    let j := atSweep f x v n
    let u := line source (seed f x v) j
    Weft.seen (device f v.length).task x (bits v) j u ∧
    prefixLength n v.length u=(state v n).length ∧ atSweep f x v (n+1)=j+u.length := by
  have a := (stage f x v e n).2.1
  refine ⟨Weft.read _ _ _ (Weft.forever _ _ _ e _) rfl,?_⟩
  dsimp only
  rw [a,measure,calendar]
  exact ⟨rfl,rfl⟩

theorem population (n : Nat) : Alphabet.count (state v n)=v.length :=
    (sum (initial v) n).trans (fixedSize v).2.2

theorem report (e : f x=false) {n : Nat} (l : 2*v.length≤n/3) :
    let u := state v n
    let z := state v (n+1)
    second (seed f x v) (atSweep f x v (n+1)) (n+1) v.length u.length (mass u) z ∧
    alternative (seed f x v) (atSweep f x v n) n v.length u := by
  obtain ⟨g,h,_⟩ := stage f x v e n
  have p := ordinary g (Nat.le_of_eq (population v n)) l h
  rw [calendar]
  exact p.2

def observed (c : Port) (x y : Word) (j n d b m : Nat) :=
    ∀k≤n/3,Seen c x y (j+output n d b k) 2 (decide (m=k))

theorem physical (e : f x=false) {n : Nat} (l : 2*v.length≤n/3) :
    let d := v.length
    let c := device f d
    let y := bits v
    let atTime := atSweep f x v
    let u := state v n
    let z := state v (n+1)
    Tally.reads c x y (atTime n) (positions u) (digits u) ∧
    Tally.reads c x y (atTime (n+1)) (pins (n+1) d u.length z) (signals d (mass u) z) ∧
    observed c x y (atTime (n+2)) (n+2) d u.length (mass z+mass u) ∧
    alternative (seed f x v) (atTime n) n d u := by
  have g : (device f v.length).accept x=false := e
  have p := stage f x v e n
  obtain ⟨q,r⟩ := report f x v e l
  have z := q.2.2.1
  rw [(stage f x v e (n+1)).2.1,←calendar] at z
  exact ⟨Tally.observe g p.2.2,Tally.observe g q.2.1,fun _ k => observes _ _ _ g (z _ k),r⟩


end Rule30.ForwardLoom.Bobbin.Trit.Wheel
