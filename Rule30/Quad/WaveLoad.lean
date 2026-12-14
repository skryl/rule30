import Rule30.Quad.WaveSeed

/-! A four-site change in the finite initial patch can supply
any four bits at a specified visit. Every earlier tap and the
chosen tap retain their locations. -/
namespace Rule30.Quad.Wave
open Ruler Glider

def word (s : Bits) (j : Int) : Row := fun k => s.pack.testBit (k-(j-3)).toNat

def install (x : Row) (j : Int) (t : Nat) (s : Bits) : Row := fun k =>
  if k<j-3 then x k else Courier.rewind x (word s j) (j+1) t k

variable {x y : Row} {j : Int} {i n t : Nat} {s : Bits}

theorem install_high (k : Int) (a : j<k) : install x j t s k=x k := by
  rw [install,if_neg (by omega)]
  exact Courier.rewind_high _ _ _ _ _ (by omega)

theorem install_low (k : Int) (a : k<j-3) : install x j t s k=x k := by
  rw [install,if_pos a]

theorem installed (x : Row) (j : Int) (t : Nat) (s : Bits) :
    cells (frame (install x j t s) t) j=s := by
  have f : ∀ k≥j-3,install x j t s k=Courier.rewind x (word s j) (j+1) t k := by
    intro k hk
    rw [install,if_neg (by omega)]
  apply unpack
  intro i hi
  rw [same f _ _ (by omega),Courier.rewind_low _ _ _ _ _ (by omega),word]
  congr 1
  omega

theorem cells_eq (h : ∀ k≥j-3,y k=x k) (t : Nat) :
    cells (frame y t) j=cells (frame x t) j := by
  rw [cells,cells,same h t _ (by omega),same h t _ (by omega),
    same h t _ (by omega),same h t _ (by omega)]

namespace Tape

variable (e : Tape)

theorem descending (h : n≤i) : e.tap i≤e.tap n := by
  induction i with
  | zero => rw [show n=0 by omega];omega
  | succ i ih =>
    by_cases z : i+1=n
    · rw [z];omega
    have := ih (by omega)
    have := e.grows i
    omega

theorem unchanged {f : Tape} (a : ∀ k>e.tap i,f.row k=e.row k) (h : n≤i) :
    f.tap n=e.tap n := by
  apply Rightmost.unique (f.edge n)
  exact (e.edge n).keep fun k hk => a k (by have := e.descending h;omega)

/-- A stated launch value, including the command bit, on a
genuinely recurring four-ray gate. -/
structure Ready (i m : Nat) (s : Bits) : Prop where
  track : Track (frame e.row (e.sample i m)) (e.tap i) .far (period i)
  state : cells (frame e.row (e.sample i m)) (e.tap i)=s

variable {e} {m : Nat}

theorem Ready.keep (h : e.Ready i m s) {f : Tape}
    (a : ∀ k≥e.tap i-3,f.row k=e.row k) : f.Ready i m s := by
  have g : f.tap i=e.tap i := e.unchanged (fun k hk => a k (by omega)) (Nat.le_refl _)
  have p : f.sample i m=e.sample i m := by rw [sample,sample,g]
  constructor
  · rw [g,p]
    exact h.track.keep (fun k hk => same a _ _ (by omega))
  rw [p,g,cells_eq a,h.state]

theorem Ready.returns (h : e.Ready i m s) (n : Nat) :
    e.Ready i (m+16*n) s := by
  have a : e.sample i (m+16*n)=e.sample i m+period i*16*n := by
    rw [sample,sample,Nat.mul_add,←Nat.mul_assoc,Nat.add_assoc]
  constructor
  · rw [a,add,Nat.mul_assoc]
    exact h.track.always _
  rw [a,add,h.track.edge.fixed.four,h.state]

theorem Ready.reaction (h : e.Ready i m s) (n : Nat) :
    let x := frame e.row (e.sample i (m+16*n))
    let j := e.tap i
    cells x j=s ∧ cells (frame x 130) j=s.write ∧
      cells (frame x 212) j=s.write.route ∧ cells (frame x 250) j=s.write.send := by
  have u := h.returns n
  have g := u.track.gate
  dsimp only
  rw [←u.state,Bits.done]
  exact ⟨rfl,g.write,g.route,g.finish⟩

variable (e)

def load (i m : Nat) (s : Bits) : Tape where
  row := install e.row (e.tap i) (e.sample i m) s
  width := e.width+(-e.tap i).toNat+3
  left := by
    intro k hk
    rw [install_low _ (by omega),e.left _ (by omega)]
  high := e.high.keep fun k hk => install_high k (by have := e.below i;omega)

theorem load_high (i m : Nat) (s : Bits) : ∀ k>e.tap i,(e.load i m s).row k=e.row k :=
  install_high

theorem load_low (i m : Nat) (s : Bits) : ∀ k<e.tap i-3,(e.load i m s).row k=e.row k :=
  install_low

theorem load_tap (m : Nat) (s : Bits) (h : n≤i) : (e.load i m s).tap n=e.tap n :=
  e.unchanged (e.load_high i m s) h

theorem loaded (a : e.width+756≤i) (m : Nat) (s : Bits) :
    (e.load i m s).Ready i m s := by
  have g := e.load_tap m s (Nat.le_refl i)
  have p : (e.load i m s).sample i m=e.sample i m := by rw [sample,sample,g]
  constructor
  · rw [g,p]
    apply ((e.visit a m).1).keep
    intro k hk
    exact same (a:=e.tap i+1) (fun k hk => e.load_high i m s k (by omega)) _ _ (by omega)
  rw [g,p]
  exact installed _ _ _ _

end Tape
end Rule30.Quad.Wave
