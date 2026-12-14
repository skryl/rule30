import Rule30.CompassChimeScan

/-!
The same two offsets measured back from either candidate provide
the physical joint-zero test. The calibrated window begins after the
scan and the primary write. Neither the test nor its offsets use n.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Chime
open Gray (index state)
open Turn (unit)
open Ruler (frame)

def base (j : Nat) := 2^j+1+unit j*3
def shift (j : Nat) (p : Bool) := if p then 49+16*j else 0
def date (j : Nat) (p : Bool) (r : Nat) := 1+unit j*(3+shift j p+r)

theorem relative (j : Nat) (p : Bool) {r : Nat} (h : r≤11) :
    date j p r+unit j*(13-r)=span j p := by
  rw [date,Nat.add_assoc,←Nat.mul_add,show 3+shift j p+r+(13-r)=16+shift j p by omega]
  cases p <;> simp only [span,shift,if_true,Bool.false_eq_true,if_false,
    slow,fast,unit,Nat.pow_succ',Nat.mul_assoc]
  · rw [Nat.mul_comm _ (16+0)];omega
  rw [Nat.mul_comm (2^j),←Nat.mul_assoc,show 2*(16+(49+16*j))=130+32*j by omega]

theorem range (j : Nat) (p : Bool) {a b : Nat} (l : a<b) (u : b≤11) :
    6*2^j<date j p a ∧ date j p a<date j p b ∧ date j p b<span j p := by
  have f := Nat.two_pow_pos (j+1)
  have v := Nat.mul_lt_mul_of_pos_left (show 3+shift j p+a<3+shift j p+b by omega) f
  have t := Nat.mul_le_mul_left (unit j) (show 3≤3+shift j p+a by omega)
  have g := relative j p u
  have z := Nat.mul_pos f (show 0<13-b by omega)
  have e : unit j*3=6*2^j := by rw [unit,Nat.pow_succ];omega
  rw [e] at t
  unfold date unit at *
  omega

namespace Panel
variable (q : Panel)

def lane (j k : Nat) := q.stream (base j+unit j*k) (q.tag j)
def offsets (j : Nat) := Turn.oriented (q.lane j)
def start (j : Nat) (p : Bool) := q.P*date j p (q.offsets j).1
def finish (j : Nat) (p : Bool) := q.P*date j p (q.offsets j).2
def reject (x : Row) (j : Nat) (p : Bool) :=
  frame x (q.start j p) (q.tag j) ^^ frame x (q.finish j p) (q.tag j)

theorem anti (j k : Nat) : q.lane j (k+4)=(!q.lane j k) := by
  rw [lane,lane,Nat.mul_add,←Nat.add_assoc,show unit j*4=2^(j+3)
    from (Nat.pow_add 2 (j+1) 2).symm]
  exact Bool.eq_not_of_ne (q.cell _ _).1

theorem window (j : Nat) (p : Bool) :
    q.P*(6*2^j)<q.start j p ∧ q.start j p<q.finish j p ∧ q.finish j p<q.P*span j p := by
  have v := Turn.ordered (q.lane j)
  obtain ⟨a,b,c⟩ := range j p v.1 v.2
  have h := q.e.positive q.i
  exact ⟨Nat.mul_lt_mul_of_pos_left a h,Nat.mul_lt_mul_of_pos_left b h,
    Nat.mul_lt_mul_of_pos_left c h⟩

theorem samples {n j : Nat} (h : j=index n) (p : Bool) :
    ∃ k, k%4=(n/2^(j+1)+p.toNat)%4 ∧ ∀ r,
      frame (q.row n) (q.P*date j p r) (q.tag j)=q.lane j (k+r) := by
  obtain ⟨a,e⟩ := residue h
  let d := n/2^(j+1)
  have t : n+1=2^j+unit j*d := by
    rw [Turn.starts h,Nat.mul_succ,←Nat.mul_assoc,←Nat.pow_succ,Nat.add_comm]
    rfl
  refine ⟨d+8*a+shift j p,?_,?_⟩
  · cases p <;> simp [shift,d] <;> omega
  intro r
  have u := q.continuous (show phase n≤phase n+date j p r by omega)
  rw [Nat.add_sub_cancel_left] at u
  rw [row,u,lane,e,t,base,date,show 2^(j+4)=unit j*8 from Nat.pow_add 2 (j+1) 3,
    Nat.mul_assoc (unit j) 8]
  simp only [Nat.mul_add (unit j)]
  rw [show 2^j+unit j*d+unit j*(8*a)+(1+(unit j*3+unit j*shift j p+unit j*r))=
      2^j+1+unit j*3+(unit j*d+unit j*(8*a)+unit j*shift j p+unit j*r) by omega]

theorem gate {n j : Nat} (h : j=index n) (p : Bool) :
    q.reject (q.row n) j p=decide ((n/2^(j+1)+p.toNat)%4=0) := by
  obtain ⟨k,e,v⟩ := q.samples h p
  rw [reject,start,finish,v,v,←e]
  exact Turn.oriented_action (q.anti j) k

theorem decision {n j : Nat} (h : j=index n) :
    q.reject (q.row n) j false=(!(state n).record j && !(state n).record (j+1)) ∧
    q.reject (q.row n) j false=Turn.branch n j ∧
    (Turn.branch n j=true → q.reject (q.row n) j true=false) := by
  have v : q.reject (q.row n) j false=Turn.branch n j := q.gate h false
  refine ⟨v.trans (Turn.inputs h),v,?_⟩
  intro b
  have a : n/2^(j+1)%4=0 := of_decide_eq_true b
  rw [q.gate h]
  exact decide_eq_false (by change ¬(n/2^(j+1)+1)%4=0;omega)

end Panel
end Rule30.Rotor.Front.Pair.Compass.Chime
