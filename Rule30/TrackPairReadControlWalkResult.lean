import Rule30.TrackPairReadControlWalkData

/-! The monotone path has speed ≤2. Subtracting t gives a unit-speed
path for a stationary tape containing just one high. -/
namespace Rule30.TrackPairRead.Control.Walk
open Rotor.Front.Pair.Compass
open Queue (stop body)
open Pulse (Word)
open Four (stride)
set_option Elab.async false
set_option maxHeartbeats 1900000

def still (p : CTS.Program) (t : Nat) := whereAt p t-t
def pin (p : CTS.Program) : Encoding where
  left := (code p).left
  right := (code p).right
  start w := site p (body w)
  data _ := [true]

theorem one (p : CTS.Program) (w : Word) (i : Int) :
    (pin p).row w i=true ↔ i=site p (body w) := by
  simp only [Encoding.row,pin,code,Queue.code,Watched.code,Period.read,List.length_cons,
    List.length_nil]
  split
  · simp_all;omega
  split
  · rename_i h
    have e : i=site p (body w) := by omega
    subst i
    simp
  simp_all
  omega

theorem speed (p : CTS.Program) (t : Nat) :
    still p t-1≤still p (t+1) ∧ still p (t+1)≤still p t+1 := by
  have := motion p t
  unfold still
  omega

theorem order (n : Nat) : rank n≤n.log2 := by
  by_cases z : n=0
  · have := small n;omega
  exact (Nat.le_log2 z).mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero z) (divides n))

theorem range (p : CTS.Program) (t : Nat) :
    stop p-↑t.log2.log2≤still p t ∧ still p t≤stop p+1 := by
  have l : cycle p t≤t.log2 := Short.ascending (Nat.div_le_self ..)
  have b := Short.ascending l
  have d : heightAt p t≤rank (cycle p t)+1 := by
    apply Nat.le_trans (Nat.sub_le _ _)
    rw [width]
    split
    · omega
    rename_i a g
    exact Nat.succ_le_succ (bounded g)
  have := order (cycle p t)
  unfold still whereAt
  omega

def pair (p : CTS.Program) (x : Row) (t : Nat) :=
  x (still p t)=true ∧ x (still p (t+1))=true

theorem constant (p : CTS.Program) (w : Word) (t : Nat) :
    pair p ((pin p).row w) t ↔ alarm p (run ((code p).row w)) t := by
  rw [correct p w (ca p w),pair,one,one]
  constructor
  · rintro ⟨a,b⟩
    apply (correct p w (ca p w) t).mp
    have r := (ca p w).right
    have x : whereAt p t=edge p w t := by unfold still at a;unfold edge;omega
    have y : whereAt p (t+1)=edge p w (t+1) := by unfold still at b;unfold edge;omega
    rw [alarm,pattern,x,y]
    exact ⟨(r t).1,(r t).2 _ (by omega),(r t).2 _ (by omega),
      (r (t+1)).1,(r (t+1)).2 _ (by omega)⟩
  rintro ⟨a,b⟩
  have h := cursor p b
  rw [←a] at h
  have g : 0<heightAt p t := by unfold whereAt site at h;omega
  have v := (pause g).mpr a
  unfold still
  omega

open DoubleRelay.Bobbin.Track

theorem cm2 (p : Two.CM.Table) (c : Two.CM.State) (cut : Nat) :
    let x := (code Fixed.source).row (Fixed.input (Two.CM.program p) (Two.CM.start p c))
    (∃t,cut<t ∧ alarm Fixed.source (run x) t) ↔ Two.CM.Terminates p c :=
  (tail Fixed.source _ cut).trans ((Fixed.correct (Two.CM.program p) (Two.CM.start p c)).trans
    ((Two.CM.correct p c).trans (Two.CM.partialRun p c)))

theorem identity (p : Two.CM.Table) (c : Two.CM.State) (cut : Nat) :
    let x := (pin Fixed.source).row (Fixed.input (Two.CM.program p) (Two.CM.start p c))
    (∃t,cut<t ∧ pair Fixed.source x t) ↔ Two.CM.Terminates p c := by
  simp only [constant]
  exact cm2 p c cut

end Rule30.TrackPairRead.Control.Walk
