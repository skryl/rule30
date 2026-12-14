import Rule30.CompassRadixRegisters

/-!
A finite program can prescribe any positive loop period, including
periods with arbitrary prime factors. Zero maxima disable blocks
until the first selected digit. The suffix remains free.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Radix
open Gray (Words)

def skip (b : Nat) (p : Program) : Program := List.replicate b 0 ++ p
def load (b : Nat) (p : Program) : Program := skip b (b::p)
def init (b : Nat) (u : Words) := (b+1)*u.x+(b-u.y)

theorem skipped (w b : Nat) (p : Program) (i : Nat) :
    modulus w (skip b p) (b+i)=modulus (w+b) p i := by
  induction b generalizing w with
  | zero => simp [skip]
  | succ b ih =>
    rw [skip,List.replicate_succ,List.cons_append,Nat.succ_add,modulus]
    simp only [top,Nat.zero_min,Nat.zero_add,Nat.one_mul,List.tail_cons]
    rw [←skip,ih,show w+1+b=w+(b+1) by omega]

theorem loaded (w b : Nat) (p : Program) :
    modulus w (load b p) (b+1)=b+1 := by
  rw [load,skipped,modulus,modulus,top,Nat.min_eq_left (by omega),Nat.mul_one]

theorem cycle (q : Panel) {w : Nat} (a : 0<w) (b : Nat) (p : Program)
    {u : Words} (g : u.y≤b) (r : Nat) {s : Nat} (z : s≤b) :
    let i := u.y+1+((b+1)*r+s)
    let c := init b u+i
    let n := rank w (load b p) c
    let v := rank w (load b p) (c+1)
    registers w (b+1) n=⟨u.x+1+r,b-s⟩ ∧
      q.crosses w (q.row n) (q.span n v) (start w (b+1))=some (decide (s=b)) ∧
      registers w (b+1) v=
        if s=b then ⟨u.x+1+r+1,b⟩ else ⟨u.x+1+r,b-s-1⟩ := by
  let c := init b u+(u.y+1+((b+1)*r+s))
  have e : c=(b+1)*(u.x+1+r)+s := by
    rw [Nat.mul_add (b+1) (u.x+1),Nat.mul_succ]
    unfold c init;omega
  have readout : registers w (b+1) (rank w (load b p) c)=⟨u.x+1+r,b-s⟩ := by
    rw [read a,loaded,e,parts (show s<b+1 by omega),Nat.add_sub_cancel]
  obtain ⟨f,t⟩ := instruction q a (load b p) c (b+1)
    (q.span (rank w (load b p) c) (rank w (load b p) (c+1)))
  rw [if_pos rfl,readout,(show decide (b-s=0)=decide (s=b) from decide_eq_decide.mpr (by omega))] at f
  rw [readout,stored a,loaded,(show decide (b-s=0)=decide (s=b) from decide_eq_decide.mpr (by omega))] at t
  refine ⟨readout,f,t.trans ?_⟩
  simp [execute]

theorem countdown (q : Panel) {w : Nat} (a : 0<w) (b : Nat) (p : Program)
    {u : Words} (g : u.y≤b) {i : Nat} (z : i≤u.y) :
    let c := init b u+i
    let n := rank w (load b p) c
    let v := rank w (load b p) (c+1)
    registers w (b+1) n=⟨u.x,u.y-i⟩ ∧
      q.crosses w (q.row n) (q.span n v) (start w (b+1))=some (decide (i=u.y)) := by
  let c := init b u+i
  have e : c=(b+1)*u.x+(b-u.y+i) := by unfold c init;omega
  have readout : registers w (b+1) (rank w (load b p) c)=⟨u.x,u.y-i⟩ := by
    rw [read a,loaded,e,parts (show b-u.y+i<b+1 by omega)]
    congr 1;omega
  have f := (instruction q a (load b p) c (b+1)
    (q.span (rank w (load b p) c) (rank w (load b p) (c+1)))).1
  rw [if_pos rfl,readout,decide_eq_decide.mpr (show u.y-i=0 ↔ i=u.y by omega)] at f
  exact ⟨readout,f⟩

end Rule30.Rotor.Front.Pair.Compass.Radix
