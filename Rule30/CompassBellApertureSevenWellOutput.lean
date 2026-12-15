import Rule30.CompassBellApertureSevenWellLocal

namespace Rule30.Watched.Control.Seven.Edge.Well
open Tag Token
open Scan (binary Digit Line)

def extra (g : Twist.Command) (t : Time) :=
  if reload t then literals (t+1) (command g t) else []
def size (t : Time) (n : Nat) := (if reload t then 75 else 0)+(n+1)
def amended (g : Twist.Command) (t : Time) (e : Bool) (y : Nat) :=
  if reload t then pack (command g t) y else edit t e y

variable {n x : Nat} (r : Nat) (p : Past) (t : Time) (σ : Scheme)

private theorem pad (h : Blank n x) (l : 77≤n) :
    parts (n-1) (writeCell t (updated t x))++padding t=
      parts (n+1) (writeCell t (updated t x)) := by
  have f (i : Nat) (u : n≤i+1) :
      writeCell t (updated t x) i=[datum (t+1) 0] := by
    have k : i≠73 := by omega
    rw [writeCell,if_neg (fun q => k q.1),raw,h.step l t i (by omega),decide_eq_false k]
    rfl
  rw [more,f n (by omega),show parts n (writeCell t (updated t x))=
      parts (n-1) (writeCell t (updated t x))++[datum (t+1) 0] by
    conv => lhs;rw [show n=n-1+1 by omega,more]
    rw [f (n-1) (by omega)],List.append_assoc]
  rfl

theorem Blank.split (h : Blank n x) (l : 77≤n) :
    parts (r+2+n) (result σ t (line r p t x))++padding t=
      parts (r+1) (result σ t (line r p t x))++
        [start (t+1) false,start (t+1) (Seven.clock (t+1).val)]++
        (extra σ.gate t++parts (n+1) (writeCell t (updated t x))) := by
  let a := result σ t (line r p t x)
  have f : parts (r+3) a=parts (r+1) a++(a (r+1)++a (r+2)) := by
    rw [more,more,List.append_assoc]
  have v : parts (n-1) (fun i => a (r+3+i))=parts (n-1) (writeCell t (updated t x)) :=
    congr (fun i _ => dataStep _ _ _ _ _ _)
  change parts (r+2+n) a++padding t=_
  rw [show r+2+n=r+3+(n-1) by omega,splitParts,f,v,List.append_assoc _ _ (padding _),
    pad _ h l]
  unfold a
  rw [pairStep,extra]
  simp only [List.append_assoc]

theorem joined (e : Bool) (y m : Nat) :
    Via σ (report t e y (m+1)) 1 (extra σ.gate t++parts (m+1) (writeCell t y)) 1
      (words (t+1) (size t m) (amended σ.gate t e y)) := by
  have a := wrote σ t y e (m+1)
  rw [extra,amended,size]
  by_cases z : reload t
  · have k : probe t=false := Bool.eq_false_iff.mpr fun u => by
      rw [probeTime u] at z;contradiction
    have f : edit t e y=y := by simp [edit,k]
    rw [if_pos z,if_pos z,if_pos z]
    rw [f] at a
    let g := command σ.gate t
    have u :
        words (t+1) (75+(m+1)) (pack g y)=words (t+1) 75 (pack g 0)++
          cells (m+1) (fun i => copyTo (t+1) (raw t y i)) := by
      rw [words,splitCells]
      congr 1
      · apply cellsEq
        intro i l
        rw [info,info,low _ l]
      apply cellsEq
      intro i _
      rw [info,raw,high,decide_eq_false (show 75+i≠73 by omega),z]
      simp
    rw [u]
    exact a.pre (literalsVia σ _ g)
  rw [if_neg z,if_neg z,if_neg z,List.nil_append,Nat.zero_add]
  simpa [words,raw,info,Bool.eq_false_iff.mpr z] using a

theorem outputs (h : Blank n x) (l : 77≤n) (e : Bool) :
    Via σ (report t e (updated t x) (n+1)) 1
      (parts (r+2+n) (result σ t (line r p t x))++padding t) 1
      (cells (r+1+2+size t n)
        (fun i => copyTo (t+1)
          (line (r+1) (firstDigit r p t x) (t+1) (amended σ.gate t e (updated t x)) i))) := by
  rw [assembled,Blank.split _ _ _ _ h l]
  have f : Via σ none 1 [start (t+1) false,start (t+1) (Seven.clock (t+1).val)]
      1 (pair (t+1)) :=
    (constant σ _ _).post (constant σ _ _)
  exact (joined t σ e _ _).pre ((retired r p t x σ).post f)

end Rule30.Watched.Control.Seven.Edge.Well
