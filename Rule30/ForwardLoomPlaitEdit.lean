import Rule30.ForwardLoomPlaitHeartbeat

/-! Change exactly the generated left child cell before the
right group. From a stored zero this changes the pending child
to a three and forces permanent rejection on an equal operand. -/
namespace Rule30.ForwardLoom.Plait
open HiddenTile.Holly.Home.Nine
open HiddenTile.Holly (Phase data)
open Bobbin (high)

def suffix (p : Stream) (n : Nat) : Stream := fun k => p (n+k)
def slot (k : Nat) := 13*k+6
def edit (k : Nat) := period6*slot k
def patch (x : Row) (k : Nat) := high (run x (edit k))

variable {x : Row} {p : Stream} {a : Phase} {i k n : Nat}

theorem rebase {k' : Nat} (g : Aligned x (control p) k' a) (h : k'=6*k) :
    Ready x (suffix p k) a := by
  rw [h] at g
  have e : control (suffix p k)=Seven.shifted (control p) (6*k) := by
    funext j
    rw [control,suffix,Seven.shifted,control,
      show (6*k+j)/6=k+j/6 by omega,show (6*k+j)%6=j%6 by omega]
  rw [Ready,e]
  exact Seven.rebased g

theorem suffixEval (p : Stream) (a : Phase) (k n : Nat) :
    eval (suffix p k) (eval p a k) n=eval p a (k+n) :=
  (split _ _ _ _ _ (fun _ _ => rfl)).symm

theorem Quiet.after (h : Quiet p a) (k : Nat) :
    Quiet (suffix p k) (eval p a k) := by
  intro m u
  obtain ⟨j,_,v,w⟩ := (probeAt _ _ _).mp u
  apply h (6*(k+j))
  rw [probeAt]
  exact ⟨k+j,rfl,v,by rwa [suffixEval] at w⟩

theorem raise (g : Aligned x (control p) n 3) :
    x 7=false ∧ Aligned (high x) (control p) n 0 ∧ ∀j,j≠7 → high x j=x j := by
  refine ⟨(g.word 7 (by decide)).symm,?_,Bobbin.one _⟩
  constructor
  · intro j l
    rw [Bobbin.one _ _ (by omega),g.base _ l]
  intro j h
  change j<8 at h
  have e : ∀r : Fin 8,(data 0).testBit r.val=
      (if (0:Int)+↑r.val=7 then true else (data 3).testBit r.val) := by decide
  rw [Bobbin.high,e ⟨j,h⟩,g.word j (by change j<10;omega)]

theorem equal (i n : Nat) : intact i i n=true := (close _ _ _).mpr fun _ _ => rfl

theorem Loaded.patch (g : Loaded x i i n) (l : k<n) (q : label i k=false) :
    Plait.leftBit x k=false ∧ Ready (Plait.patch x k) (suffix (plan i i n) (slot k)) 0 ∧
      ∀j,j≠7 → Plait.patch x k j=run x (edit k) j := by
  have a := g.saved l (equal i k)
  rw [q] at a
  have u := raise a
  exact ⟨u.1,rebase u.2.1 rfl,u.2.2⟩

theorem cut (h : 0<k) (l : k<n) (q : label i k=false) :
    eval (suffix (plan i i n) (slot k)) 0 7=6 := by
  let w := suffix (packet false false false) 6
  have e (t : Nat) (u : t<7) : suffix (plan i i n) (slot k) (0+t)=w t := by
    rw [suffix,Nat.zero_add,slot,Nat.add_assoc,visit _ _ l (by omega),describe,
      decide_eq_false (by omega),q]
    rfl
  rw [show (7:Nat)=0+7 by decide,split _ w _ 0 7 e]
  rfl

theorem rejected (h : 0<k) (l : k<n) (q : label i k=false) (t : Nat) :
    eval (suffix (plan i i n) (slot k)) 0 (7+t)=eval (plan i i n) 6 (slot k+(7+t)) := by
  rw [←Nat.add_assoc,←suffixEval (plan i i n)]
  have u : eval (plan i i n) 6 (slot k+7)=6 := by
    rw [fixed,if_pos (by unfold slot;omega)]
  rw [u,split _ (suffix (plan i i n) (slot k+7)) _ 7 t,cut h l q]
  intro j _
  rw [suffix,suffix,Nat.add_assoc]

theorem lost (h : 0<k) (l : k<n) (q : label i k=false) :
    Quiet (suffix (plan i i n) (slot k)) 0 := by
  intro m u
  obtain ⟨a,_,v,w⟩ := (probeAt _ _ _).mp u
  rw [suffix,listening,endAt] at v
  have z : 7≤a := by unfold slot at v;omega
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le z
  rw [rejected h l q,fixed,if_neg (by omega)] at w
  contradiction

end Rule30.ForwardLoom.Plait
