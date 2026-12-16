import Rule30.QueueVetoRekeyCausal
import Rule30.PentaVeilUniversal

/-! The same rekeyed installation supports the Veil boot protocol
from zero with no externally supplied input length. -/
namespace Rule30.QueueVeto.Rekey
open Penta.Veil
open Rotor.Front.Pair.Compass.Queue (Panel)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

open Boot (walk seed seek request last)
variable (p : CTS.Program) (q : Panel) (w : Word) (k r : Nat)

def reader := back p q w (seed q w) k r
def station := row p q w (seed q w) k r
def visit (j : Nat) := walk p q (reader p q w k r) (w.length+j)

variable (clock : 2∣q.P) (fits : w.length≤k+1)
include clock fits

theorem lengthProbe (i : Nat) (l : i<w.length) :
    request q (reader p q w k r) (seek i)=last w.length i := by
  rw [←Boot.answer q w i l,request,request,Boot.offset,Boot.size_start,Nat.add_sub_cancel]
  exact observed p q w _ k r clock _ (Int.le_of_lt (q.decreasing (by unfold rank Boot.ray;omega))) _

theorem seekFirst (i : Nat) (l : i<w.length) :
    walk p q (reader p q w k r) i=seek i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [walk,ih (by omega),Boot.step,if_pos (Boot.quiet i),
      lengthProbe p q w k r clock fits i (by omega),
      last,decide_eq_false (by omega),if_neg (by decide),Boot.carry]

theorem begin (g : w≠[]) :
    walk p q (reader p q w k r) w.length=start w.length := by
  have a := List.length_pos_iff.mpr g
  obtain ⟨i,z⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt a)
  rw [z,walk,seekFirst p q w k r clock fits i (by omega),Boot.step,if_pos (Boot.quiet i),
    lengthProbe p q w k r clock fits i (by omega),last,decide_eq_true (by omega),if_pos rfl,Boot.offset]

theorem progress (j : Nat) (l : j≤k) (u : line p w j≠[]) :
    visit p q w k r j=opening p q (reader p q w k r) w.length j ∧
    visit p q w k r j%8≠0 := by
  have keep := retained p q w (seed q w) k r clock
  have g (i : Nat) (e : i≤k) (a : line p w i≠[]) :
      opening p q (reader p q w k r) w.length i%8≠0 := by
    obtain ⟨M,_,b⟩ := schedule (Boot.known q w) keep e (earlier_live p w i a)
    rw [reader,b]
    exact Boot.busy _ _ _ _ a
  induction j with
  | zero =>
    have b : visit p q w k r 0=opening p q (reader p q w k r) w.length 0 := by
      rw [visit,Nat.add_zero,begin p q w k r clock fits u];rfl
    exact ⟨b,by rw [b];exact g _ l u⟩
  | succ j ih =>
    obtain ⟨a,b⟩ := ih (by omega) (earlier_live p w (j+1) u j (by omega))
    have v : visit p q w k r (j+1)=opening p q (reader p q w k r) w.length (j+1) := by
      rw [visit,←Nat.add_assoc,walk,Boot.step]
      change (if visit p q w k r j%8=0 then _ else advance p q _ (visit p q w k r j))=_
      rw [if_neg b,a];rfl
    exact ⟨v,by rw [v];exact g _ l u⟩

theorem observe (j : Nat) (l : j≤k) (u : line p w j≠[]) :
    let t := visit p q w k r j
    t%8≠0 ∧ cursor t=j ∧ head q (reader p q w k r) t=(line p w j).head?.getD false := by
  obtain ⟨a,b⟩ := progress p q w k r clock fits j l u
  refine ⟨b,?_⟩
  dsimp only
  rw [a]
  have h := retained p q w (seed q w) k r clock
  exact ⟨(dimensions (Boot.known q w) h l (earlier_live p w j u)).1,
    literal (Boot.known q w) h l u⟩

theorem after (u : line p w k≠[]) :
    q.P*readAt (visit p q w k r k)+1<whenRaw p q w (seed q w) k r := by
  rw [(progress p q w k r clock fits k (Nat.le_refl _) u).1]
  exact delayed p q w _ k r clock (Boot.known q w) u fits

theorem ownDate (u : line p w k≠[]) :
    q.P*choose p k r (readAt (visit p q w k r k)%period k)+1=
      whenRaw p q w (seed q w) k r := by
  rw [(progress p q w k r clock fits k (Nat.le_refl _) u).1,reader,
    recomputed p q w _ k r clock (Boot.known q w) u]
  rfl

end Rule30.QueueVeto.Rekey
