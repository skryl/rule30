import Rule30.TrackSpoolSpindlePortalShadeCell

/-!
The fifteenth-tick carrier toggles the first downstream slot.
The slot returns after two pulses. The next cut physically emits
one 30-tick pulse per pair with a distinct remainder marker.
The new period is essential.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
variable {x s : Tape} {n i : Nat} {a b c : Bool}

def many (u : Trace) (k : Nat) := (train u.reverse [] k).reverse
def odd (i : Nat) := decide (i%2=1)
def flag (a d : Bool) := (if d then clock else []) ++ mark (a ^^ d)
def pair (b : Bool) := issueBit (clock++clock) b
def residual (a b d : Bool) := issueBit (flag a d) b
def half (i : Nat) (a b : Bool) := many (pair b) (i/2) ++ residual a b (odd i)

theorem laws (b : Bool) :
    next clock b=(!b) ∧ next (clock++clock) b=b ∧
    next (pair b) false=true ∧ next (pair b) true=false ∧ (pair b).length=30 := by
  cases b <;> decide +kernel

theorem strings :
    pair false=digits "121222021212121202001212020202" ∧
    residual false false false=digits "1221200212" ∧
    residual false false true=digits "121222021212121212200212" := by decide +kernel

theorem more (u : Trace) (k : Nat) : many u (k+1)=u++many u k := by
  rw [many,many,append_train,List.reverse_append,
    show train u.reverse [] 1=u.reverse by simp [train],List.reverse_reverse]

theorem paired (i : Nat) (a : Bool) :
    signal i (phase a i)=many (clock++clock) (i/2)++flag a (odd i) := by
  suffices ∀k i : Nat,i/2=k → signal i (phase a i)=many (clock++clock) k++flag a (odd i) from
    this _ _ rfl
  intro k
  induction k with
  | zero =>
    intro i e
    have q : i=0 ∨ i=1 := by omega
    rcases q with rfl|rfl <;> rfl
  | succ k ih =>
    intro i e
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤i by omega)
    have y := ih m (by omega)
    rw [more,List.append_assoc,show odd (2+m)=odd m by simp [odd,show (2+m)%2=m%2 by omega],
      ←y,show phase a (2+m)=phase a m by simp [phase,show (2+m)%2=m%2 by omega],
      signal,Nat.add_comm 2 m,append_train,List.reverse_append,List.append_assoc]
    rfl

theorem passed (k : Nat) (b : Bool) (v : Trace) :
    issueBit (many (clock++clock) k++v) b=many (pair b) k++issueBit v b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [more,more,List.append_assoc,part,(laws b).2.1,ih,List.append_assoc]
    rfl

theorem divides (p : Future x n (signal i (phase a i))) :
    Future x (n+1) (half i a (x n)) := by
  have e := pushOne p
  rw [paired,passed] at e
  exact e

theorem quotient (l : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead c))
    (d : drop x n=load a (fun k=>if k=0 then b else s (k-1))) :
    Future (steps x 60) (n+90) (half i a b) ∧ drop (steps x 60) (n+90)=s := by
  obtain ⟨w,t⟩ := Stage.unpack d
  have p := (split (issue l w h)).2
  have g := (forward l h d).2
  have u := congrFun g 0
  change steps x 60 (n+89)=b at u
  have f := divides p
  rw [u] at f
  refine ⟨f,?_⟩
  funext k
  have r := congrFun g (k+1)
  rw [drop,if_neg (by omega),Nat.add_sub_cancel,show n+89+(k+1)=n+90+k by omega] at r
  exact r

end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
