import Rule30.ForwardLoomReel

/-! A finite alphabet on two lanes, with up to thirteen
additional independent lanes left free in every slot. -/
namespace Rule30.ForwardLoom.Reel

inductive Record where
  | empty
  | last
  | data (value : Bool)
deriving DecidableEq, Repr

namespace Record

def flag : Record → Bool
  | data _ => true
  | _ => false
def payload : Record → Bool
  | empty => false
  | last => true
  | data b => b

theorem ext {a b : Record} (h : a.flag=b.flag) (e : a.payload=b.payload) : a=b := by
  cases a <;> cases b <;> simp_all [flag,payload]

end Record

abbrev Stream := Int → Record

def tracks (s : Stream) (extra : Labels) : Labels := fun j =>
  if j%17=6 then true
  else if j%17=12 then false
  else if j%17=0 then (s (-(j/17))).payload
  else if j%17=16 then (s (-((j+1)/17))).flag
  else extra j

def Has (f : Labels) (s : Stream) :=
  Free f ∧ (∀ i : Int,f (-17*i)=(s i).payload) ∧
    ∀ i : Int,f (-17*i-1)=(s i).flag

variable {s : Stream} {f : Labels}

theorem installed (s : Stream) (e : Labels) : Has (tracks s e) s := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i q;rw [tracks,if_pos q]
  · intro i q;rw [tracks,if_neg (by omega),if_pos q]
  · intro i
    rw [tracks,if_neg (by omega),if_neg (by omega),if_pos (by omega),
      show -(-17*i/17)=i by omega]
  intro i
  rw [tracks,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
    show -((-17*i-1+1)/17)=i by omega]

def advance (s : Stream) (k : Nat) : Stream := fun i => s (i+↑k)
def sense (x : Row) (j : Int) (a : Record) :=
  x (port j-26)=a.flag ∧ x (port j)=a.payload

theorem Has.moved (h : Has f s) (k : Nat) : Has (move f k) (advance s k) := by
  refine ⟨Free.move _ h.1,?_,?_⟩
  · intro i
    rw [move,show -17*i-17*↑k= -17*(i+↑k) by omega,h.2.1];rfl
  intro i
  rw [move,show -17*i-1-17*↑k= -17*(i+↑k)-1 by omega,h.2.2];rfl

theorem Has.read (h : Has f s) (j : Int) : sense (row f) j (s (-j)) := by
  rw [sense,show port j-26=26*(-17*(-j)-1) by unfold port;omega,
    show port j=26*(-17*(-j)) by unfold port;omega,literal,literal,h.2.1,h.2.2]
  exact ⟨rfl,rfl⟩

theorem Has.inOrder (h : Has f s) (k : Nat) (j : Int) (a : Record) :
    sense (run (row f) (period*k)) j a ↔ s (↑k-j)=a := by
  rw [conveyor]
  have e := (h.moved k).read j
  rw [advance,show -j+↑k=↑k-j by omega] at e
  exact ⟨fun u => Record.ext (e.1.symm.trans u.1) (e.2.symm.trans u.2),
    fun u => by rw [←u];exact e⟩

end Rule30.ForwardLoom.Reel
