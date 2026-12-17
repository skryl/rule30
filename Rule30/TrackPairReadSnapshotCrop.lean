import Rule30.TrackPairReadSnapshotWidth

/-! Agreement from the terminator of the shorter word through the
right edge suffices, even when the proposed queue is much longer
than the real one. -/
namespace Rule30.TrackPairRead.Snapshot.Width
open Rotor.Front.Pair.Compass
open Queue (Panel panel body)
open TrackFlag.Walk (date phase request valid wins index cycle)
open TrackFlag.Glide (P pos)
open Ruler (frame)
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 1900000

variable {p : CTS.Program} {e t : Nat} {w : Word}

def depth (m : Nat) := 3*m+3

theorem before (p : CTS.Program) (w : Word) (m : Nat) (l : m≤w.length) :
    west p w<(panel p).tap (depth m) := by
  have a := far (panel p) (3*m+1) 2 (by decide)
  rw [show 3*m+1+2=3*m+3 by omega] at a
  have f : (panel p).source=(-2:Int) := rfl
  have s : size (panel p) (3*m+1)≤lead p w := by
    have k : height m≤height w.length := Nat.pow_le_pow_right (by decide) (by omega)
    have b := Nat.mul_le_mul_left (panel p).P (Nat.mul_le_mul_left 16 k)
    unfold size
    rw [show 3*m+1+2=3*m+3 by omega,Nat.pow_add]
    refine Nat.le_trans ?_ b
    rw [height,show 16=2*2^3 by rfl]
    apply Nat.le_of_eq
    ac_rfl
  have b : 0<lead p w := Nat.mul_pos (pos p) (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
  unfold west depth
  omega

theorem repeatCount (w : Word) (m : Nat) (l : m≤w.length) : 2^depth m ∣ blocks w := by
  rw [blocks,show 16*height w.length=2*height (w.length+1) by rw [up];omega]
  exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 (by unfold depth;omega)) _

theorem strobe (p : CTS.Program) (w : Word) (n : Nat) :
    frame ((Queue.code p).row w) (P p*n)=(panel p).stream (body w+1+n) := by
  rw [Queue.encoded,Queue.install,Queue.Panel.deck]
  change (panel p).after ((panel p).stream (Queue.launch 0 w)) n=_
  rw [(panel p).clock,Queue.formula,Nat.pow_zero,Nat.one_mul]

theorem agreement (d : t+lead p w=date p e) {m : Nat} (l : m≤w.length)
    (i : Int) (lo : (panel p).tap (depth m)<i) (hi : i≤(panel p).source) :
    frame (padded p w) t i=(panel p).stream (index p w e) i := by
  have h : blocks w≤phase e (request p e) := by
    apply Nat.le_of_mul_le_mul_left _ (pos p)
    change lead p w≤date p e
    omega
  obtain ⟨k,v⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm] at v
  have y : t=P p*k := by
    rw [date,v,Nat.mul_add] at d
    unfold lead at d
    omega
  rw [protectedSuffix p w t i (Int.lt_trans (before p w _ l) lo),y,strobe,index,v,←Nat.add_assoc]
  exact (((panel p).band _ _ _).mp (((panel p).period _ _ _).mpr (repeatCount w m l)) i lo hi).symm

theorem shorter (g : valid p e) (a : possible p e) (l : w.length≤(initial p e).length)
    (h : 2^depth w.length ∣ index p w e) : wins p w e := by
  have b := shift g a w
  have x : depth w.length≤TrackFlag.Walk.exponent e := by
    have h := reduced g
    unfold depth
    unfold precision at h
    omega
  have d : 2^depth w.length ∣ 3*cycle e :=
    Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 x) _
  obtain ⟨r,y⟩ := h
  obtain ⟨s,z⟩ := d
  have u : body w<2^depth w.length :=
    Nat.lt_of_lt_of_le (Queue.bounded _) (Nat.pow_le_pow_right (by decide) (by unfold depth;omega))
  have v : r≤s := by
    by_cases k : s+1≤r
    · have f := Nat.mul_le_mul_left (2^depth w.length) k
      rw [Nat.mul_succ,←y,←z] at f
      omega
    omega
  have j : height (w.length+1)=2^depth w.length := by rw [height,depth,Nat.mul_succ]
  have f := Nat.mul_le_mul_left (2^depth w.length) v
  rw [←y,←z] at f
  have q := align w.length (s-r) (initial p e) [] w (by simp) (by
    rw [body,Nat.mul_zero,Nat.add_zero,j,Nat.mul_sub,←y,←z]
    omega)
  exact (expected ..).mpr ⟨a,by simpa using q.symm⟩

theorem cropped (d : t+lead p w=date p e) (g : valid p e) (a : possible p e) :
    reads (frame (padded p w) t) 0 (narrow p e)=true ↔ wins p w e := by
  rw [reads,zeros]
  have q := (panel p).geometry (precision p e)
  have v : (panel p).source=(-2:Int) := rfl
  constructor
  · intro h
    let k := min (initial p e).length w.length
    have l : k≤w.length := Nat.min_le_right ..
    have j : k≤(initial p e).length := Nat.min_le_left ..
    have f : (panel p).tap (precision p e)≤(panel p).tap (depth k) := by
      by_cases b : k=(initial p e).length
      · rw [b]
        exact Int.le_refl _
      exact Int.le_of_lt ((panel p).decreasing (by unfold depth precision;omega))
    have u : 2^depth k ∣ index p w e := by
      apply ((panel p).reset _ _).mp
      apply ((panel p).blank _ _).mpr
      have r := (((panel p).blank 0 _).mp (((panel p).reset (index p w e) 0).mpr (by simp))).1
      refine ⟨r,?_⟩
      intro i lo hi
      rw [←agreement d l i lo (Int.le_of_lt hi)]
      unfold narrow at h
      exact h _ (by omega) (by omega)
    by_cases b : w.length≤(initial p e).length
    · rw [show k=w.length from Nat.min_eq_right b] at u
      exact shorter g a b u
    rw [show k=(initial p e).length from Nat.min_eq_left (by omega)] at u
    exact (target g a).mp u
  intro h i lo hi
  have j := ((expected ..).mp h).2
  have k : (initial p e).length≤w.length := by rw [j];exact Nat.le_refl _
  unfold narrow at lo hi
  rw [agreement d k i (by change (panel p).tap (precision p e)<i;omega) (by omega)]
  exact (((panel p).blank _ _).mp (((panel p).reset _ _).mpr ((target g a).mpr h))).2 _ (by omega) (by omega)

end Rule30.TrackPairRead.Snapshot.Width
