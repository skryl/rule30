import Rule30.GridRevisitPhaseForkWakeSubtractTriple
import Rule30.LampStopBorrowTripleRead

/-!
Three raw cells distinguish zero and one on any nonempty operand.
The two enabled flags respond to a single control site at the
arrival of the command. All other input data and the routing
word stay untouched even in the intervention test. These are
timed observations, with no claim about later coincidences.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Three
open LampStop.Borrow
open LampStop.Borrow.Triple
open HiddenTile (Strip)
open HiddenTile.Relay (put)
set_option maxHeartbeats 3500000
set_option maxRecDepth 4500

def length (w : List Bool) := start .two+10*w.length
def Tests (x : Row) (w : List Bool) (c : Bool) :=
  let u := length w
  (run x (u+2) (Route.ray+1-↑u)=true ↔ c=true ∧ number w=0) ∧
  run x (u+11) (Route.ray+4-↑u)=false ∧
  (run x (u+13) (Route.ray+4-↑u)=true ↔ c=true ∧ number w=1)

theorem one {w : List Bool} (l : 0<w.length) :
    number (LampStop.Borrow.result true w)=0 ↔ number w=1 := by
  have v := debit true w
  have b : 2≤2^w.length :=
    Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 1≤w.length from l)
  cases e : last true w
  · rw [e,Bool.toNat_false,Bool.toNat_true] at v
    omega
  have h := ((underflow true w).mp e).2
  rw [e,Bool.toNat_true] at v
  omega

theorem tests {x : Row} {w : List Bool} {c : Bool} (l : 0<w.length)
    (h : Ready x Route.ray (start .two) c false c w) : Tests x w c := by
  obtain ⟨s,t,u⟩ := h.flags
  have q : last false (LampStop.Borrow.result c w)=false := by
    apply Bool.eq_false_iff.mpr
    intro b; exact Bool.false_ne_true ((underflow _ _).mp b).1
  rw [Tests,length]
  rw [s,t,q,u,no_borrow,underflow,underflow]
  cases c <;> simp [one l]

theorem live (a m : Nat) (w : List Bool) (l : 0<w.length) (c : Bool) :
    let x := source .two a m w c
    let t := date .two a m w
    let j := Route.ray+↑t
    let u := length w
    run x t (j+1)=c ∧
    (run x (t+(u+2)) (j+1-↑u)=true ↔ c=true ∧ number w=0) ∧
    run x (t+(u+11)) (j+4-↑u)=false ∧
    (run x (t+(u+13)) (j+4-↑u)=true ↔ c=true ∧ number w=1) := by
  have g := tests (c:=c) l (ready .two a m w c)
  have r := (Route.ready a m (code .two w) c).state
  rw [Route.contact,Ruler.frame] at r
  rw [Tests,contact,Route.contact] at g
  dsimp only [source,date]
  refine ⟨?_,?_⟩
  · rw [show Route.ray+↑(Route.date a m (code .two w))+1=Route.ray+1+↑(Route.date a m (code .two w)) by omega];exact r
  simp only [later,show Route.ray+1-↑(length w)+↑(Route.date a m (code .two w))=
      Route.ray+↑(Route.date a m (code .two w))+1-↑(length w) by omega,
    show Route.ray+4-↑(length w)+↑(Route.date a m (code .two w))=
      Route.ray+↑(Route.date a m (code .two w))+4-↑(length w) by omega] at g
  exact g

def altered (c b d : Bool) := (Front.window c b &&& 0x3fffd) + 2*d.toNat

theorem edit {x : Row} {j : Int} {c b : Bool} (d : Bool)
    (h : Strip x j 18 (Front.window c b)) :
    Strip (put x (j+1) d) j 18 (altered c b d) := by
  have g : ∀a b d : Bool,∀i : Fin 18,
      (altered a b d).testBit i.val=
      if i.val=1 then d else (Front.window a b).testBit i.val := by decide +kernel
  intro i l
  rw [put,g c b d ⟨i,l⟩,h i l]
  congr 1
  apply propext
  dsimp only
  omega

theorem redirect (c b d : Bool) :
    trim (process (boot (Front.pairs (altered c b d) 0 9)) (route .two))=key d false d := by
  cases c <;> cases b <;> cases d <;> decide +kernel

theorem written (a m : Nat) (w : List Bool) (c d : Bool) :
    Ready (put (contact .two a m w c) (Route.ray+1) d) Route.ray
      (start .two) d false d w := by
  obtain ⟨b,z⟩ := Front.active a m (code .two w) c
  have r := Front.bits (edit d z) 9 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at r
  have h := ((Route.ready a m (code .two w) c).write d).data
  obtain ⟨s,e⟩ := follow (n:=9) (route .two) (Triple.program w) h
  rw [Nat.zero_add,driven _ _ 0,r] at s
  rw [Nat.zero_add] at e
  refine ⟨e,by unfold Valid;simp,?_⟩
  rw [contact,start,s,redirect]

theorem diagnostic (a m : Nat) (w : List Bool) (l : 0<w.length) (c d : Bool) :
    Tests (put (contact .two a m w c) (Route.ray+1) d) w d :=
  tests l (written a m w c d)

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Three
