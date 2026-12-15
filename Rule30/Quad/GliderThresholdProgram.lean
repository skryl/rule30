import Rule30.Quad.GliderThresholdFirst

/-! A fixed expansion of each instruction turns the signed sum into
a crossing displacement. No information about the sum is used in
the input preparation. -/
namespace Rule30.Quad.Glider.Threshold
open Tally (program elapsed count)
open Branch (Block)
open Lamp.Block (total plus many)
open List (replicate)

def expand (w : Block) : Block := w.flatMap (fun o => replicate 592 o)
def body (w : Block) := expand w ++ [.dec,.dec]
def code (w : Block) := body w ++ replicate (37*w.length+15) pause
def input (w : Block) := seed (code w)
def strike (n d : Nat) := time (629*n+17)-92-116104*d

theorem expand_append (u v : Block) : expand (u++v)=expand u++expand v := by simp only [expand,List.flatMap_append]

theorem wide (w : Block) : (expand w).length=592*w.length := by
  induction w with
  | nil => rfl
  | cons a w h =>
    rw [←List.singleton_append,expand_append,List.length_append,h]
    simp only [expand,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_replicate,
      List.length_append,List.length_cons,List.length_nil]
    omega

theorem size (w : Block) : (body w).length=592*w.length+2 ∧
    (code w).length=629*w.length+17 := by
  simp [code,body,wide]
  omega

theorem firstOp (o : Tally.Op) : total [o]=o.change := by simp [total,count,program]

theorem lowerBound (w : Block) : -(w.length:Int)≤total w := by
  induction w with
  | nil => simp [total,count]
  | cons a w h =>
    have c : -1≤a.change := by
      cases a with
      | sense p q | test p q => cases p <;> cases q <;> decide
      | _ => decide
    rw [←List.singleton_append,plus,firstOp,List.length_append]
    simp only [List.length_cons,List.length_nil]
    omega

theorem magnify (w : Block) : total (expand w)=592*total w := by
  induction w with
  | nil => change (0:Int)=592*0;decide
  | cons a w ih =>
    rw [←List.singleton_append,expand_append,plus,plus,firstOp,ih,
      show expand [a]=replicate 592 a by simp only [expand,List.flatMap_cons,List.flatMap_nil,List.append_nil],many]
    omega

theorem amount (w : Block) : total (body w)=592*total w-2 := by
  rw [body,plus,magnify,show total [.dec,.dec]= -2 by decide]
  omega

theorem uniform {w : Block} {i : Nat} (l : (body w).length≤i) (h : i<(code w).length) :
    program (code w) i=pause := by
  rw [program,dif_pos h]
  simp only [code,List.getElem_append_right l,List.getElem_replicate]

theorem finalCount (w : Block) (i : Nat) (l : (body w).length≤i) (h : i≤(code w).length) :
    count (program (code w)) i=592*total w-2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  induction n with
  | zero =>
    rw [Nat.add_zero]
    rw [code,Lamp.Block.prefixSum _ _ _ (Nat.le_refl _)]
    exact amount w
  | succ n ih =>
    rw [Nat.add_succ,count,ih (by omega) (by omega),uniform (by omega) (by omega),show pause.change=0 by rfl,Int.add_zero]

theorem hits (w : Block) (d : Nat) (g : total w= -(d:Int)) :
    First (input w) (strike w.length d) := by
  let i := (code w).length-23*d
  have lo := lowerBound w
  obtain ⟨a,b⟩ := size w
  have l : (body w).length+6≤i := by unfold i;omega
  have h : i≤(code w).length := by unfold i;omega
  have z := finalCount w i (by omega) h
  have u := Tally.offset (program (code w)) i
  have e : strike w.length d=elapsed (program (code w)) i := by
    unfold strike time i at *
    omega
  rw [e]
  apply aligned (code w) i (by omega) h
  · unfold source i at *
    omega
  intro k x y
  exact uniform (by omega) (by omega)

theorem misses (w : Block) (g : 0<total w) : ¬seen (input w) := by
  have z := finalCount w (code w).length (by have := size w;omega) (Nat.le_refl _)
  exact delayed (by have := size w;omega) (by omega)

theorem verdict (w : Block) : seen (input w) ↔ total w≤0 := by
  constructor
  · intro z
    exact Int.le_of_not_gt (fun g => misses w g z)
  intro g
  exact ⟨_,(hits w (-total w).toNat (by omega)).1⟩

theorem phases (w : Block) (k : Int) :
    (k≤low (629*w.length+17) → input w k=Lamp.left k) ∧
    (source (629*w.length+17)+38≤k → input w k=false) := by
  rw [←(size w).2]
  exact exteriors (code w) (37*w.length+1) (by rw [(size w).2];omega) k

end Rule30.Quad.Glider.Threshold
