import Rule30.NandFuseJoint

/-! Independent data, selectors and payloads. A single ordinary
Rule 30 orbit performs both nonlinear updates of the entire vector. -/
namespace Rule30.NandFuse.Array
open Pulse
open NandPair (nand)

def encode (m : Nat) (f : Nat → Three) : Program := fun k =>
  if k < 3*m then
    let c := f (k/3)
    if k%3=0 then (false,!c.q)
    else if k%3=1 then (c.p,c.r)
    else (false,false)
  else (false,true)

def code (n : Nat) (f : Nat → Three) := encode (key n+1) (spread f)
def tape (n : Nat) (f : Nat → Three) := seed (code n f) true

theorem fixed (m : Nat) (f : Nat → Three) :
    (∀ i < -1494*(m:Int), seed (encode m f) true i =
      (packet (false,true)).testBit (497-(-i-1).toNat%498)) ∧
    ∀ i ≥ 4, seed (encode m f) true i = false := by
  constructor
  · intro i hi
    have hn : i < 0 := by omega
    have ho : encode m f ((-i-1).toNat/498) = (false,true) := by
      rw [encode,if_neg (by omega)]
    simp only [seed,Packet.Machine.initial,hn,if_true,show reader.width=498 by rfl,ho]
    rfl
  intro i hi
  exact blank (encode m f) true i (by omega)

variable {m n i : Nat}

theorem stored (f : Nat → Three) (hi : i < m) :
    encode m f (stage i) = ((f i).p,(f i).r) ∧
    reg (encode m f) true (stage i) = (f i).q := by
  have start : reg (encode m f) true (3*i) = true := by
    cases i with
    | zero => rfl
    | succ k =>
      have e : encode m f (3*k+2) = (false,false) := by
        simp only [encode,if_pos (show 3*k+2<3*m by omega),
          if_neg (show ¬(3*k+2)%3=0 by omega),if_neg (show ¬(3*k+2)%3=1 by omega)]
      rw [show 3*(k+1)=3*k+2+1 by omega,reg,e]
      simp [nand]
  have op : encode m f (3*i) = (false,!(f i).q) := by
    simp only [encode,if_pos (show 3*i<3*m by omega),
      if_pos (show 3*i%3=0 by omega),show 3*i/3=i by omega]
  unfold stage
  constructor
  · simp only [encode,if_pos (show 3*i+1<3*m by omega),if_neg (show ¬(3*i+1)%3=0 by omega),
      if_pos (show (3*i+1)%3=1 by omega),show (3*i+1)/3=i by omega]
  rw [reg,start,op]
  simp [nand]

theorem simultaneous (f : Nat → Three) (hi : i ≤ n) (phase : Nat) :
    Trace (tape n f) (slot i) (date n phase) (f i).q (f i).r (f i).p := by
  have g := initial (code n f) true (slot i)
  have e := stored (spread f) (Nat.lt_succ_of_le (key_le hi))
  rw [found] at e
  change code n f (slot i) = _ ∧ reg (code n f) true (slot i) = _ at e
  rw [e.1,e.2] at g
  have a := common (blank (code n f) true) hi phase
  unfold tape
  constructor
  · constructor <;> rw [a _ _ (by omega)]
    · exact g.gate.high
    · exact g.gate.op
    exact g.gate.data
  · exact (a _ _ (by omega)).trans g.answer
  · exact (a _ _ (by omega)).trans g.data
  · exact (a _ _ (by omega)).trans g.oldP
  · exact (a _ _ (by omega)).trans g.oldR
  intro j hj
  exact (g.frame _ hj).trans (a _ _ (by omega)).symm

/-- Use three distinct sweeps. The second consumes the first
triples on the same three rays and the third consumes all the
second results including their computed enables. -/
theorem sweeps (f : Nat → Three) (hi : i ≤ n) (phase : Nat) :
    let s := tape n f
    let a := address 0 i
    let t := date n phase
    let u := date n (phase+1)
    let v := date n (phase+2)
    let b := f i
    let g := cell s (t+277)
    let j := cell s (u+279)
    cell s (t+267) a = !b.p ∧ cell s (t+267) (a+4) = b.q ∧
    view g a = first b.q b.r b.p ∧
    view (cell s (u+277)) a = view g a ∧
    view j a = update (view g a) ∧
    mode j a = enable b.q b.r (view g a) ∧
    view (cell s (v+279)) a = view j a ∧
    mode (cell s (v+279)) a = mode j a ∧
    cell s (v+281) a = second (mode j a) (view j a) ∧
    cell s (v+281) a = (b.p ^^ (b.q && b.r)) ∧
    cell s (v+282) a = !b.p := by
  have a := simultaneous f hi phase
  have b := simultaneous f hi (phase+1)
  have c := simultaneous f hi (phase+2)
  have table (x y z : Bool) :
      enable x y (first x y z) = (!x || y) ∧
      second (!x || y) (update (first x y z)) = (z ^^ (x && y)) := by
    decide +revert
  simp only [address,Int.add_zero]
  rw [a.oldP,a.oldR,a.full.1,b.full.1,b.full.2.1,b.full.2.2.1,
    c.full.2.1,c.full.2.2.1,c.full.2.2.2.1,c.full.2.2.2.2,
    (table _ _ _).1,(table _ _ _).2]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem change_all (f v w : Nat → Three) (hi : i ≤ n) (phase later : Nat) :
    let a := address 0 i
    let s := cell (tape n f) (date n 0+277)
    let b := f i
    let u := cell (scatter s 0 v n) (phase*span n+2)
    let z := scatter u 0 w n
    view u a = update (v i) ∧ mode u a = enable b.q b.r (v i) ∧
    view z a = w i ∧ cell z (later*span n+2) a = second (enable b.q b.r (v i)) (w i) := by
  have g := simultaneous f hi 0
  exact independent (Pulse.front (blank _ _) _) (by decide) (by decide) hi
    (by simpa [address] using of_window g.frame) v w phase later

end Rule30.NandFuse.Array
