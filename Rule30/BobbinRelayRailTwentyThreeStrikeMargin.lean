import Rule30.BobbinRelayRailTwentyThreeStrikeBlock
import Rule30.BobbinRelayRailTwentyThreeStrikeRestore

/-! At least 249 ticks separate first contacts, uniformly over all inputs. In particular a clocked observer at 230 ticks per tile has an increasing margin before the first physical disturbance. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {k i t n d u : Nat} {x : Row} {a : Data}

theorem protectedTo.relax (h : protectedTo x a i t d) (e : d≤n) : protectedTo x a i t n :=
  fun j l => h j (by omega)

theorem protectedTo.next (h : protectedTo x a i t d) : protectedTo x a i (t+1) (d+2) :=
  (shrink h).relax (by omega)

theorem delay (h : tailEq (sample x i t) (sample (idle a) i t)) (e : n≤248) :
    protectedTo x a i (t+n) 370 := by
  have c (m : Nat) (b : m≤246) : protectedTo x a i (t+m) 366 :=
    (corridor h b).relax (speedAt _ _ b)
  by_cases v : n≤246
  · exact (c n v).relax (by omega)
  have p := (c 246 (by omega)).next
  rcases show n=247 ∨ n=248 by omega with w|w
  · rw [w];exact p.relax (by omega)
  rw [w];exact p.next

theorem Contact.gap (q : Contact (active k a) a i t)
    (f : Contact (active k a) a (i+1) u) : t+249≤u := by
  apply Nat.le_of_not_gt
  intro l
  have m := q.spacing f
  have g := delay (q.fresh (same k a)) (show u-t≤248 by omega)
  rw [Nat.add_sub_of_le (by omega : t≤u)] at g
  have e (j : Int) (v : j≤2) :
      sample (active k a) (i+1) u j=sample (idle a) (i+1) u j := by
    have b := g (j-372) (by omega)
    rw [sample,sample,show pin i+(j-372)=pin (i+1)+j by unfold pin;omega] at b
    exact b
  exact f.changed (by rw [intact,command,command,e 1 (by decide),e 2 (by decide)])

theorem Contact.lower (q : Contact (active k a) a i t) : 23*k+249*i<t := by
  induction i generalizing t with
  | zero => exact Nat.lt_of_not_ge (fun u => q.changed (early k a 0 t (by omega)))
  | succ i ih =>
    obtain ⟨u,_,_,h⟩ := first k a i
    have m := ih h
    have d := h.gap q
    omega

theorem ready (a : Data) (h : u≤249*i) : pins 0 u a i=(a i ^^ pattern u) := by
  have b (v : Nat) (l : v<u) : intact (active 0 a) a i v := by
    apply Classical.byContradiction
    intro f
    obtain ⟨s,p,g⟩ := firstOf f
    have e := g.lower
    omega
  exact ((shield (same 0 a) b) 0 (by decide)).trans (phaseAt a i u)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
