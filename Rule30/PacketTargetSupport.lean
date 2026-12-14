import Rule30.PacketTargetBack

/-!
A fixed 456-periodic left background and a blank right background.
At most 227 copy records align the phase for every finite input. The
bound for the initial patch is linear in the number of records and
in the number of final ordinary commands.
-/
namespace Rule30.Diagonal.Packets
open Ground
open Forward (Op Ready)

def align (xs : Records) :=
  xs ++ List.replicate ((228-xs.length%228)%228) (true,false)

theorem alignment (xs : Records) :
    (align xs).length%228 = 0 ∧ (align xs).length ≤ xs.length+227 := by
  simp only [align,List.length_append,List.length_replicate]
  omega

theorem fold_append (xs ys : Records) (x : Bool) :
    fold (xs++ys) x = fold ys (fold xs x) := by
  induction xs generalizing x with
  | nil => rfl
  | cons c xs ih => rcases c with ⟨a,b⟩;rw [List.cons_append,fold,ih,fold]

theorem aligned_value (xs : Records) (x : Bool) : fold (align xs) x = fold xs x := by
  have e (n : Nat) (v : Bool) : fold (List.replicate n (true,false)) v = v := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,fold,ih];cases v <;> rfl
  rw [align,fold_append,e]

private theorem ground {r : Row} {t : Nat} {j : Int} {x : Bool} {q : List Op}
    (h : Ready (run r t) j x (finiteProgram q)) (phase : (j-t+4)%456 = 0) :
    EqualTo (right r t) stock (j-t-1-456*q.length) := by
  intro i hi
  let k := (j-t-i-1).toNat/456
  let m := (i+t-(j-456*((k:Int)+1))).toNat
  have lt : m<456 := by unfold m k;omega
  have le : q.length≤k := by unfold k;omega
  have e := chunk h k m lt
  rw [finiteProgram,List.getElem?_eq_none le,Option.getD_none,
      show j-456*((k:Int)+1)+m=i+t by unfold m k;omega] at e
  rw [right,stock,show ((i+4)%456).toNat=m by unfold m k;omega]
  exact e.symm

def programRow (x : Bool) (xs : Records) (q : List Op) :=
  installRow x (align xs) (finiteProgram q)

def leftStock := right stock 10

def bound (xs : Records) (q : List Op) :=
  5 + 482*(align xs).length + 456*q.length + 512*(2+330*(align xs).length)

theorem fixed_background (x : Bool) (xs : Records) (q : List Op) :
    Blank (programRow x xs q) ∧
    EqualTo (programRow x xs q) leftStock (-↑(bound xs q)) := by
  have b := (installed x (align xs) (finiteProgram q)).1
  have e := finish x (align xs) (finiteProgram q)
  let k := (align xs).length
  have p : k%228=0 := (alignment xs).1
  have a := (frame_iff b (89*k) (by omega : 0<2+241*k)).mp e
  rw [show 89*k+(2+241*k)=2+330*k by omega] at a
  have f := ground a (by omega)
  have g : right stock (10+(2+330*k)) = stock := by
    rw [reduced,show (10+(2+330*k))%12=0 by omega]
    funext i;simp [right,run]
  rw [← g] at f
  have d := past (a:=10) f
  refine ⟨b,?_⟩
  rw [show -↑(bound xs q) = (↑(89*k:Nat):Int)-↑(2+241*k:Nat)-↑(2+330*k:Nat)-1-
    456*q.length-512*↑(2+330*k:Nat) by unfold bound k;omega]
  exact d

theorem standard (x : Bool) (xs : Records) (q : List Op) (k : Nat) :
    Frame (pairAt (programRow x xs q) (89*(align xs).length+84*k))
      (2+241*(align xs).length+228*k) (track (finiteProgram q) (fold xs x) k)
      (shift (finiteProgram q) k) := by
  have h := forever x (align xs) (finiteProgram q) k
  rwa [aligned_value] at h

end Rule30.Diagonal.Packets
