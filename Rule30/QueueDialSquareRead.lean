import Rule30.QueueDialSquareFilm

/-! Synchronization with the live final move, its two endpoints,
and the entire moving continuation of the diagnostic copy. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Square
open Ruler (frame)
open Plan.Packed (ones ones_bit)

def exactAt (done : Bool) (x : Row) (t : Nat) :=
  mark done (frame x t)=true ∧ ∀i<t,mark done (frame x i)=false

variable (x y done : Bool)

theorem synchronized (q : x≠y) : exactAt done (row x y) (when done x) := by
  obtain ⟨h,p⟩ := checked x y done
  rw [if_neg q] at p
  have b : when done x<span := by cases done <;> cases x <;> decide
  refine ⟨(maskAt (installed x y) h done _).mpr ?_,?_⟩
  · rw [Nat.mod_eq_of_lt b,p.1]
  intro t l
  rw [←Bool.not_eq_true,maskAt (installed x y) h,Nat.mod_eq_of_lt (by omega : t<span)]
  have u := congrArg (fun w : Nat => w.testBit t) p.2
  dsimp only at u
  rw [Nat.testBit_and,ones_bit,decide_eq_true l,Bool.and_true,Nat.zero_testBit] at u
  rw [u]
  decide

theorem dark (t : Nat) : mark done (frame (row x x) t)=false := by
  obtain ⟨h,p⟩ := checked x x done
  rw [if_pos rfl] at p
  rw [←Bool.not_eq_true,maskAt (installed x x) h,p,Nat.zero_testBit]
  decide

theorem answer :
    (∃t,mark done (frame (row x y) t)=true) ↔ Halts CTS.next CTS.halted (start x y) := by
  rw [verdict]
  constructor
  · rintro ⟨t,p⟩ rfl
    rw [dark] at p
    contradiction
  intro h
  exact ⟨_,(synchronized x y done h).1⟩

theorem launch (q : x≠y) :
    let c := clock x y
    let k := command x
    let t := elapsed x y k
    let e := elapsed x y (k+1)
    Binary.State c (state x y k) t ∧ Binary.parse c 3 (c.row t) k [false]=true ∧
    Binary.State c (state x y (k+1)) e ∧ Binary.parse c 3 (c.row e) (k+1) []=true ∧
    c.row t (c.tap (k+1))=false ∧ c.tap (k+1)+↑t=pos x ∧
    exactAt false c.x t ∧ exactAt true c.x e := by
  dsimp only
  obtain ⟨_,_,a,b,d,g⟩ := generated x y q
  have h := advance x y _ (first x y q)
  have f := h.2.1
  rw [a] at f
  obtain ⟨u,l,r⟩ := Binary.reaches (c:=clock x y) (p:=machine)
    (show (clock x y).E=Binary.age 0 (tape x y) from rfl) (first x y q)
  refine ⟨h.1,f,⟨command x+1,u,l,r⟩,?_,?_,?_,?_,?_⟩
  · exact (Binary.parsed _ l r _ _).mpr ⟨rfl,d.symm⟩
  · rw [b,address x y q,Fast.Clock.row,show (clock x y).P=1 from rfl,Nat.one_mul]
    change frame (row x y) (readTime x) (↑(pin x))=false
    rw [frame,arrive x y q]
    cases x <;> decide +kernel
  · rw [address x y q,b,pos,Int.natCast_add]
  · rw [b]
    exact synchronized x y false q
  rw [g]
  exact synchronized x y true q

theorem editedTop :
    Fast.Top (fun i => fork x (i+↑(readTime x))) 1 (edited x) := by
  intro i
  have a : (contact x ^^^ 2^(pin x+readTime x-1))>>>readTime x=edited x := by
    cases x <;> decide
  dsimp only
  rw [fork,show (1:Int)+↑i+↑(readTime x)=0+1+↑(readTime x+i:Nat) by omega,
    Tower.Sentry.Canal.upper,←Nat.testBit_shiftRight,a]

theorem muted (t : Nat) :
    let r : Row := fun i => fork x (i+↑(readTime x))
    mark done (frame r t)=false := by
  obtain ⟨h,g⟩ := cut x done
  dsimp only
  rw [←Bool.not_eq_true,maskAt (editedTop x) h,g,Nat.zero_testBit]
  decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Square
