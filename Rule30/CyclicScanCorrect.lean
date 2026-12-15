import Rule30.CyclicScanSource

/-! One fixed Encoding and one fixed all-tick Detector work for all
inputs to the (11,00) program. Both exterior periods are common to the
entire family. The detector's first hit occurs after the data scan. -/
namespace Rule30.CyclicScan
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

open CyclicBank (move beginTape program Stops)

theorem exhausted (e : Bool) (w : Input) : w.flatMap (result e)=[] ↔ high w=0 := by
  induction w with
  | nil => exact iff_of_true rfl rfl
  | cons p w ih =>
    rw [List.flatMap_cons,List.append_eq_nil_iff,ih]
    unfold high
    rw [List.map_cons,List.count_cons,result]
    cases p.1 <;> cases e <;> simp [live]

theorem cycle (e : Bool) (b : List Bool) (q : move (state e b) b.length=state e b) :
    Stops (state e b) ↔ b=[] := by
  constructor
  · rintro ⟨n,h⟩
    by_cases d : b=[]
    · exact d
    have r (k : Nat) : move (state e b) (b.length*k)=state e b := by
      induction k with
      | zero => rw [Nat.mul_zero];rfl
      | succ k ih => rw [Nat.mul_succ,CyclicBank.move.join,ih,q]
    have p : 0<b.length := by cases b <;> simp_all
    have l : n≤b.length*n := Nat.le_mul_of_pos_left n p
    have z := CyclicBank.absorb h (b.length*n-n)
    change move (move (state e b) n) _=_ at z
    rw [←CyclicBank.move.join,Nat.add_sub_of_le l,r] at z
    change CTS.halted (state e b)
    rw [z];exact h
  intro d;subst b
  exact ⟨0,rfl⟩

theorem stops (v : List Bool) : Stops (beginTape v) ↔ high (encode v)=0 := by
  obtain ⟨a,b,c⟩ := rounds v
  rw [CyclicBank.shift _ v.length,a,CyclicBank.shift _ ((encode v).flatMap emit).length,b,
    cycle _ _ c,exhausted]

def base (n : Nat) : Int := -4*↑(deadline n)-8

theorem left (w : Input) (i : Int) (l : i<base w.length) :
    board w i=decide (i%2=1) := by
  unfold base at l
  rw [board,if_pos (by unfold port;omega),Station.tail _ _ _ (by unfold port;omega)]
  exact decide_eq_decide.mpr (by unfold port;omega)

theorem right (w : Input) (i : Int) (l : launch w.length+234≤i) :
    board w i=(tile false).testBit ((i-launch w.length)%26).toNat := by
  rw [board,if_neg (by unfold launch port deadline at *;omega),raw]
  rw [if_neg (by omega),if_neg (by omega)];rfl

def patch (w : Input) :=
  List.ofFn fun i : Fin (launch w.length+234-base w.length).toNat =>
    board w (base w.length+↑i.val)

def code : Encoding where
  left := Station.code.left
  right := Station.code.right
  start := fun v => base (encode v).length
  data := fun v => patch (encode v)

theorem encoded (v : List Bool) : code.row v=board (encode v) := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i l
    rw [left _ _ l]
    have e : ∀ j, Station.code.left.read j=decide (j%2=0) := by
      intro j
      simp only [Station.code,Period.read,List.get_eq_getElem]
      by_cases g : j%2=0
      · simp [g]
      simp [show j%2=1 by omega]
    rw [e];apply decide_eq_decide.mpr
    unfold base at *;omega
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    congr 1;omega
  rename_i g
  simp only [patch,List.length_ofFn] at g
  have a : 0≤launch (encode v).length+234 := by unfold launch;omega
  have b : base (encode v).length≤0 := by unfold base;omega
  rw [right _ _ (by omega)]
  simp only [Station.code,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn,patch]
  congr 1;omega

theorem correct (v : List Bool) :
    Halts CTS.next CTS.halted (CTS.initial program v) ↔
      Balance.detector.eventually (code.row v) := by
  rw [encoded,alarm]
  exact stops v

theorem firstReport (v : List Bool) (t : Nat) :
    Balance.firstAt (code.row v) t ↔
      Stops (beginTape v) ∧ t=report (encode v).length := by
  rw [encoded,first,stops]

end Rule30.CyclicScan
