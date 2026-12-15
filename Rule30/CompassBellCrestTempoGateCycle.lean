import Rule30.CompassBellCrestTempoGateStock

namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Gate.Stock

def make (p k : Nat) (h : 0<p) (f : Nat → Bool) (g : Nat → Bool) : Encoding where
  left := ⟨List.ofFn fun i : Fin p => f i.val,by rw [List.length_ofFn];exact h⟩
  right := ⟨[false],by decide⟩
  start _ := -793
  data _ := List.ofFn fun i : Fin k => g i.val

theorem make_left (p k : Nat) (h : 0<p) (f g : Nat → Bool) (i : Int) (hi : i< -793) :
    (make p k h f g).row [] i=f ((-793-i-1).toNat%p) := by
  simp only [Encoding.row,make,if_pos hi,Period.read,List.length_ofFn,
    List.get_eq_getElem,List.getElem_ofFn]

theorem make_patch (p k : Nat) (h : 0<p) (f g : Nat → Bool) (i : Int) (lo : -793≤i)
    (hi : i< -793+↑k) : (make p k h f g).row [] i=g (i+793).toNat := by
  simp only [Encoding.row,make,List.length_ofFn]
  rw [if_neg (by omega),dif_pos (by omega)]
  simp only [List.get_eq_getElem,List.getElem_ofFn,show i-(-793)=i+793 by omega]

def code (s : Bool) := make 647 803 (by decide)
  (fun i => (stamp).testBit (646-i))
  (fun i => if i<793 then (stamp).testBit i else (word s).testBit (i-793))

def seed (s : Bool) := (code s).row []

theorem left (s : Bool) (i : Int) (hi : i< -793) :
    seed s i=(stamp).testBit (646-((-793-i-1).toNat%647)) := by
  unfold seed code
  rw [make_left _ _ _ _ _ _ hi]

theorem block (s : Bool) : Strip (seed s) (0-793) 793 (stamp) := by
  intro i hi
  unfold seed code
  rw [make_patch _ _ _ _ _ _ (by omega) (by omega)]
  simp only [show (0-793+↑i+793:Int).toNat=i by omega,if_pos hi]

theorem start (s : Bool) : Live (seed s) 0 s true := by
  refine ⟨?_,block s,?_⟩
  · intro i hi
    unfold seed code
    rw [make_patch _ _ _ _ _ _ (by omega) (by omega)]
    simp only [if_neg (show ¬(0+↑i+793:Int).toNat<793 by omega),
      show (0+↑i+793:Int).toNat-793=i by omega]
  intro i hi
  by_cases l : i< -793
  · rw [left _ _ l,left _ _ (by omega),
      show (-793-(i-647)-1).toNat%647=(-793-i-1).toNat%647 by omega]
  have h := block s (i+793).toNat (by omega)
  rw [show 0-793+↑(i+793).toNat=i by omega] at h
  rw [h]
  by_cases e : i< -146
  · rw [left _ _ (by omega),show 646-((-793-(i-647)-1).toNat%647)=(i+793).toNat
      by omega]
  have f := (block s (i+146).toNat (by omega)).trans (overlap _ (by omega))
  rwa [show 0-793+↑(i+146).toNat=i-647 by omega,
    show 647+(i+146).toNat=(i+793).toNat by omega] at f

variable {x : Row} {j : Int} {s b : Bool}

theorem Live.flip (p : Live x j s b) : Live (Five.Stock.flip x (j-1)) j s (!b) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [Five.Stock.flip,if_neg (by omega),p.1 _ hi]
  · intro i hi
    rw [Five.Stock.flip,p.2.1 i hi]
    by_cases h : i=792
    · subst i
      rw [if_pos (by omega),(shape b).2.2.1,(shape (!b)).2.2.1]
    rw [if_neg (by omega)]
    have a := congrArg (fun v : Nat => v.testBit i)
      ((shape b).2.2.2.trans (shape (!b)).2.2.2.symm)
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true (show i<792 by omega),Bool.true_and] using a
  intro i hi
  rw [Five.Stock.flip,Five.Stock.flip,if_neg (by omega),if_neg (by omega),p.2.2 _ hi]

def asked (x : Row) (j : Int) :=
  run x 9 (j+1) ≠ run (Five.Stock.flip x (j-1)) 9 (j+1)

theorem Live.raw (p : Live x j s b) :
    run x 9 (j+1)=(!(x (j+8) && x (j-1))) := by
  rw [show j+1=j-7+8 by omega,p.next.control,p.control,p.literal]
  rfl

theorem Live.asked (p : Live x j s b) : Stock.asked x j ↔ x (j+8)=true := by
  rw [Stock.asked,p.raw,p.flip.raw,p.control,p.literal,p.flip.control,p.flip.literal]
  cases s <;> cases b <;> decide

def phase (s : Bool) : Nat → Bool
  | 0 => s
  | n+1 => !phase s n

theorem Live.forever (p : Live x j s true) (n : Nat) :
    Live (run x (9*n)) (j-7*↑n) (phase s n) true := by
  induction n with
  | zero => simpa only [Nat.mul_zero,run,Int.natCast_zero,Int.mul_zero,Int.sub_zero,phase] using p
  | succ n ih =>
    rw [phase,Nat.mul_succ,run_add,show j-7*↑(n+1)=j-7*↑n-7 by omega]
    have h := ih.next
    rw [nand,Bool.and_true] at h
    exact h

theorem ordinary (s : Bool) (n : Nat) :
    let y := run (seed s) (9*n)
    let j := 0-7*(↑n:Int)
    y (j-1)=true ∧ y (j+8)=phase s n ∧
    (asked y j ↔ y (j+8)=true) ∧ (asked (run y 9) (j-7) ↔ ¬asked y j) := by
  have h := (start s).forever n
  refine ⟨h.literal,h.control,h.asked,?_⟩
  dsimp only
  rw [h.asked,h.next.asked,h.control,h.next.control,nand,Bool.and_true,Bool.not_eq_true']
  cases phase s n <;> decide

theorem opposite (s : Bool) (n : Nat) : phase (!s) n=(!phase s n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [phase,phase,ih]

theorem effect (p : Live x j true true) (n : Nat) :
    let k := j-7-7*↑n
    let a := run x (9+9*n)
    let b := run (Five.Stock.flip x (j-1)) (9+9*n)
    a (k+8)≠b (k+8) ∧ (asked a k ↔ ¬asked b k) := by
  have f := p.next.forever n
  have g := p.flip.next.forever n
  dsimp only
  rw [run_add,run_add,f.asked,g.asked,f.control,g.control,
    show nand true (!true)=(!(nand true true)) by decide,opposite]
  cases phase (nand true true) n <;> decide

end Rule30.HiddenTile.Difference.Pivot.Tempo.Gate.Stock
