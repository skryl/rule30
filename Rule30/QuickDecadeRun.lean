import Rule30.QuickDecade

/-!
A finite sequence of boundary pairs determines a sparse left rail.
If the right word agrees with the exposed pair bits, the physical
run has that schedule exactly and enters the prescribed terminal rail.
-/
namespace Rule30.Quick.Decade

def packed (r : Rail) (x : Nat) : Row := fun i =>
  if i≤0 then r (-i).toNat else x.testBit (i-1).toNat

theorem west (r : Rail) (x k : Nat) : packed r x (-↑k)=r k := by
  rw [packed,if_pos (by omega),show (- -↑k:Int).toNat=k by omega]

theorem east (r : Rail) (x k : Nat) : packed r x (1+↑k)=x.testBit k := by
  rw [packed,if_neg (by omega),show ((1:Int)+↑k-1).toNat=k by omega]

def Matches (q : Pair) (x : Nat) := (q.1||x.testBit 0)=(q.1||q.2)

theorem one (r : Rail) (q : Pair) (x : Nat) (m : Matches q x) :
    step (packed (pull r q) x)=packed r (Watched.tick q.1 x) := by
  funext i
  by_cases p : i≤0
  · obtain ⟨j,rfl⟩ : ∃ j : Nat, i= -↑j := ⟨(-i).toNat,by omega⟩
    rw [step,west,west,show -↑j-1= -(↑(j+1:Nat):Int) by omega,west]
    cases j with
    | zero =>
      rw [Int.natCast_zero,Int.neg_zero,Int.zero_add,
        show (1:Int)=1+↑(0:Nat) by decide,east]
      change (r 0 ^^ (q.1||q.2) ^^ (q.1||x.testBit 0))=r 0
      rw [m];simp
    | succ j =>
      rw [show -↑(j+1:Nat)+1= -(↑j:Int) by omega,west]
      change (r (j+1) ^^ (pull r q (j+1)||pull r q j) ^^
        (pull r q (j+1)||pull r q j))=r (j+1)
      simp
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [step,east,east,show (1:Int)+↑j+1=1+↑(j+1:Nat) by omega,east]
  cases j with
  | zero =>
    rw [show (1:Int)+↑(0:Nat)-1= -(↑(0:Nat):Int) by decide,west,head,Watched.tick_zero]
  | succ j =>
    rw [show (1:Int)+↑(j+1:Nat)-1=1+↑j by omega,east,Watched.tick_next]

def word (x : Nat) (f : Schedule) : Nat → Nat
  | 0 => x
  | n+1 => Watched.tick (f n).1 (word x f n)

def Accepts (x : Nat) (f : Schedule) (n : Nat) :=
  ∀ t<n, Matches (f t) (word x f t)

def start (r : Rail) (f : Schedule) (n x : Nat) := packed (rewind r f 0 n) x

variable {x n : Nat} {f : Schedule}

theorem Accepts.run (h : Accepts x f n) (r : Rail) (t : Nat) (l : t≤n) :
    Rule30.run (start r f n x) t=packed (rewind r f t (n-t)) (word x f t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Rule30.run,ih (by omega),show n-t=n-(t+1)+1 by omega,rewind,one _ _ _ (h t l),word]

theorem Accepts.final (h : Accepts x f n) (r : Rail) :
    Rule30.run (start r f n x) n=packed r (word x f n) := by
  rw [h.run _ _ (by omega),Nat.sub_self,rewind]

theorem Accepts.pin (h : Accepts x f n) (r : Rail) (t : Nat) (l : t<n) :
    Rule30.run (start r f n x) t 0=(f t).1 := by
  rw [h.run _ _ (by omega),show n-t=n-(t+1)+1 by omega,rewind]
  rfl

end Rule30.Quick.Decade
