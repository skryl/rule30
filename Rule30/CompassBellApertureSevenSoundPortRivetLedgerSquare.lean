import Rule30.CompassBellApertureSevenSoundPortRivetLedgerCounts

/-! An optional quadratic installation removes the ordering promise.
It prepares one AND or NAND per ordered pair of data positions.
Those local pair tests are performed by the installer. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Ledger

def cross (u v : Data) := u.flatMap fun a=>v.map fun b=>a && b
def grid (u v : Data) :=
  cross u u++invert (cross u v)++invert (cross u v)++cross v v
def threshold (u v : Data) := 2*(u.length*v.length)
def full (n : Nat) (u v : Data) := seed n (threshold u v) (grid u v)

theorem crossLength (u v : Data) : (cross u v).length=u.length*v.length := by
  induction u with
  | nil => simp [cross]
  | cons d u ih =>
    unfold cross at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.add_mul]
    omega

theorem crossHigh (u v : Data) : (cross u v).count true=u.count true*v.count true := by
  induction u with
  | nil => simp [cross]
  | cons d u ih =>
    unfold cross at *
    rw [List.flatMap_cons,List.count_append,ih,List.count_cons]
    cases d
    · have e : (v.map fun _=>false).count true=0 := by
        clear ih
        induction v with
        | nil => rfl
        | cons y v hy => simp [List.count_cons,hy]
      simp [e]
    simp [Nat.add_mul,Nat.add_comm]

theorem squareLength (u v : Data) :
    (grid u v).length=(u.length+v.length)*(u.length+v.length) := by
  simp only [grid,invert,List.length_append,List.length_map,crossLength,Nat.mul_add,Nat.add_mul]
  rw [Nat.mul_comm v.length u.length]
  omega

theorem difference (u v : Data) :
    (grid u v).count true+2*(u.count true*v.count true)=
    threshold u v+u.count true*u.count true+v.count true*v.count true := by
  have a := negated (cross u v)
  rw [crossLength,crossHigh] at a
  simp only [grid,threshold,List.count_append,crossHigh]
  omega

theorem square (a b : Nat) : 2*(a*b)≤a*a+b*b ∧ (2*(a*b)<a*a+b*b ↔ a≠b) := by
  have f (p d : Nat) :
      2*(p*(p+d))≤p*p+(p+d)*(p+d) ∧ (2*(p*(p+d))<p*p+(p+d)*(p+d) ↔ p≠p+d) := by
    by_cases e : d=0
    · subst d;simp only [Nat.add_zero];omega
    have g : 0<d*d := Nat.mul_pos (by omega) (by omega)
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm d p]
    omega
  by_cases h : a≤b
  · have g := f a (b-a)
    rwa [Nat.add_sub_of_le h] at g
  have g := f b (a-b)
  rwa [Nat.add_sub_of_le (by omega : b≤a),Nat.mul_comm b a,Nat.add_comm (b*b),ne_comm] at g

theorem both (n : Nat) (u v : Data) :
    (Sound.alarmBit.eventually (full n u v) ↔ exhausts u v) ∧
    ((∃i,Meter.Thirteen.alarm (run (full n u v)) i) ↔ exhausts u v) ∧
    Pin.Verdict (run (full n u v)) (due ((u.length+v.length)*(u.length+v.length)) (threshold u v)) n
      (decide (u.count true≠v.count true)) := by
  have d := difference u v
  have s := square (u.count true) (v.count true)
  have l : threshold u v≤(grid u v).count true := by omega
  have e : threshold u v<(grid u v).count true ↔ u.count true≠v.count true := by omega
  have a := signals n l
  have b := verdict n l
  have q : decide (threshold u v<(grid u v).count true)=decide (u.count true≠v.count true) := by
    apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,decide_eq_true_eq,e]
  rw [e,←halts] at a
  rw [q,squareLength] at b
  exact ⟨a.1,a.2,b⟩

end Ledger

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
