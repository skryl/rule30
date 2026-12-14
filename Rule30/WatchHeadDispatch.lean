import Rule30.WatchHeadContact

/-!
The same six-cell reader waits for an unbounded delay and receives a
remote four-bit command. A moving test recognizes the first arrival
without a deadline. Five ticks later the selected output is present.
All four unary operations, or a selector between independent near and
far data, share this controller.
-/
namespace Rule30.HeadDispatch
open Ruler (frame add same origin)
open Packet (Has evolve)
open Plan.Packed (join)

def Header (x : Row) (j : Int) := Has x (j-6) 6 35

/-- The word 110001 in physical site order is immediately left of j.
A signal is a departure from zero at one of the next three rays right
of j while this fixed header is present. -/
def Signal (x : Row) (j : Int) : Prop :=
  Header x j ∧ (x (j+1)=true ∨ x (j+2)=true ∨ x (j+3)=true)

def Gap (x : Row) (j : Int) (t : Nat) :=
  ∀ i, j<i → i<j+2*↑t → x i=false

def Command (x : Row) (r : Int) :=
  x r=true ∨ x (r+1)=true ∨ x (r+2)=true ∨ x (r+3)=true

def select (a b c d : Bool) := if b then a else if c then !a else !d

variable {x : Row} {j : Int} {t : Nat}

private theorem two (x : Row) (j : Int) (n : Nat) :
    frame x (n+1) j=localRule (frame x n j) (frame x n (j+1)) (frame x n (j+2)) := by
  simp only [frame,run,step]
  congr 2 <;> omega

theorem empty_cone (g : Gap x j t) {s : Nat} {k : Int}
    (lo : j<k) (hi : k+2*↑s<j+2*↑t) : frame x s k=false := by
  have h : frame x s k=frame (fun _ => false) s k :=
    light_cone (fun i l r => g i (by omega) (by omega))
  have z (u : Nat) (i : Int) : frame (fun _ => false) u i=false := by
    induction u generalizing i with
    | zero => rfl
    | succ u ih => rw [two,ih,ih,ih];rfl
  exact h.trans (z _ _)

theorem arrival (pos : 0<t) (g : Gap x j t) :
    let r := j+2*↑t
    let z := frame x t
    z j=(x j ^^ x r) ∧ z (j+1)=(x r || x (r+1)) ∧
    (x r=false → x (r+1)=false → z (j+2)=x (r+2)) ∧
    (x r=false → x (r+1)=false → x (r+2)=false → z (j+3)=x (r+3)) := by
  dsimp only
  refine ⟨HeadBoundary.clear pos g,?_,?_,?_⟩
  · cases t with
    | zero => omega
    | succ t =>
      let r := j+2*↑(t+1:Nat)
      have l : frame x t (j+1)=false := empty_cone g (by omega) (by omega)
      have a : frame x t (j+2)=x r := by
        by_cases z : t=0
        · rw [z,origin,show j+2=r by unfold r;omega]
        rw [frame,HeadBoundary.clear (by omega) (fun i hi lo => g i (by omega) (by omega)),
          g (j+2) (by omega) (by omega),show j+2+2*↑t=r by unfold r;omega]
        simp
      have b (u : x r=false) : frame x t (j+3)=x (r+1) := by
        by_cases z : t=0
        · rw [z,origin,show j+3=r+1 by unfold r;omega]
        have h : ∀ i, j+3<i → i<j+3+2*↑t → x i=false := by
          intro i p q
          by_cases d : i=r
          · exact d ▸ u
          exact g i (by omega) (by unfold r at *;omega)
        rw [frame,HeadBoundary.clear (by omega) h,
          g (j+3) (by omega) (by omega),show j+3+2*↑t=r+1 by unfold r;omega]
        simp
      change frame x (t+1) (j+1)=(x r || x (r+1))
      rw [two,show j+1+1=j+2 by omega,show j+1+2=j+3 by omega,l,a,localRule]
      cases z : x r
      · rw [b z];simp
      simp
  · intro a b
    have z (i : Int) (h : j<i) (l : i<j+2+2*↑t) : x i=false := by
      by_cases p : i=j+2*↑t
      · rwa [p]
      by_cases q : i=j+2*↑t+1
      · rwa [q]
      exact g _ h (by omega)
    rw [frame,HeadBoundary.clear pos (fun i lo hi => z i (by omega) hi),
      z (j+2) (by omega) (by omega),show j+2+2*↑t=j+2*↑t+2 by omega]
    simp
  intro a b c
  have z (i : Int) (h : j<i) (l : i<j+3+2*↑t) : x i=false := by
    by_cases p : i=j+2*↑t
    · rwa [p]
    by_cases q : i=j+2*↑t+1
    · rwa [q]
    by_cases w : i=j+2*↑t+2
    · rwa [w]
    exact g _ h (by omega)
  rw [frame,HeadBoundary.clear pos (fun i lo hi => z i (by omega) hi),
    z (j+3) (by omega) (by omega),show j+3+2*↑t=j+2*↑t+3 by omega]
  simp

private def tag (a : Bool) : Nat := join 1 6 35 a.toNat

private theorem header_table (a : Bool) :
    Packet.agree 6 (evolve (tag a) 8) 35=true ∧
    (evolve (tag a) 7).testBit 4=true ∧
    (evolve (tag a) 7).testBit 1=false := by
  cases a <;> decide +kernel

theorem Header.advance (h : Header x j) (g : Gap x j 8) :
    Header (frame x 8) j ∧ ¬Header (frame x 7) j ∧ frame x 7 (j-5)=false := by
  have a : Has x (j-6+↑(6:Nat)) 16 (x j).toNat := by
    intro i hi
    by_cases z : i=0
    · rw [z,show j-6+↑(6:Nat)+↑(0:Nat)=j by omega]
      cases x j <;> rfl
    rw [g (j-6+↑(6:Nat)+↑i) (by omega) (by omega)]
    have p : (x j).toNat≤1 := by cases x j <;> decide
    exact Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt p (Nat.one_lt_two_pow (by omega)))
  have b : Has x (j-6) 22 (tag (x j)) := Has.append h a
  constructor
  · have k := (b.after 8 (m:=6) (by decide)).replace (Nat.le_refl _) (header_table _).1
    intro i hi
    rw [k _ hi,frame,show j-6+↑(8:Nat)+↑i=j-6+↑i+↑(8:Nat) by omega]
  constructor
  case right =>
    have w := b.after 7 (m:=6) (by decide) 1 (by decide)
    rw [(header_table _).2.2,show j-6+↑(7:Nat)+↑(1:Nat)=j-5+↑(7:Nat) by omega] at w
    exact w.symm
  intro d
  have p := b.after 7 (m:=6) (by decide) 4 (by decide)
  rw [(header_table _).2.1] at p
  have q := d 4 (by decide)
  rw [frame,show j-6+↑(4:Nat)+↑(7:Nat)=j-6+↑(7:Nat)+↑(4:Nat) by omega,←p] at q
  contradiction

theorem shrink {s : Nat} (g : Gap x j t) (l : s≤t) :
    Gap (frame x s) j (t-s) := by
  intro i a b
  exact empty_cone g a (by omega)

theorem Header.wait (h : Header x j) (m : Nat) (g : Gap x j (8*m)) :
    Header (frame x (8*m)) j := by
  induction m with
  | zero => simpa [origin]
  | succ m ih =>
    have a := ih (fun i l r => g i l (by omega))
    have k : Gap (frame x (8*m)) j 8 := by
      have d := shrink g (show 8*m≤8*(m+1) by omega)
      rwa [show 8*(m+1)-8*m=8 by omega] at d
    rw [Nat.mul_succ,add]
    exact (a.advance k).1

/-- The first hit is at 8m, with an every-tick detector. No value
of m has to be supplied to the detector. -/
theorem first (h : Header x j) (m : Nat) (pos : 0<m)
    (g : Gap x j (8*m)) (d : Command x (j+16*↑m)) :
    Signal (frame x (8*m)) j ∧ ∀ s<8*m, ¬Signal (frame x s) j := by
  constructor
  · refine ⟨h.wait m g,?_⟩
    obtain ⟨_,b,c,e⟩ := arrival (by omega) g
    rw [show j+2*↑(8*m:Nat)=j+16*↑m by omega] at b c e
    cases p : x (j+16*↑m)
    · cases q : x (j+16*↑m+1)
      · cases r : x (j+16*↑m+2)
        · refine .inr (.inr ((e p q r).trans ?_))
          simpa [Command,p,q,r] using d
        exact .inr (.inl ((c p q).trans r))
      exact .inl (by rw [b,q];simp)
    exact .inl (by rw [b,p];rfl)
  intro s hs hit
  by_cases early : s+1<8*m
  · obtain ⟨_,a⟩ := hit
    rw [empty_cone g (by omega) (by omega),empty_cone g (by omega) (by omega),
      empty_cone g (by omega) (by omega)] at a
    simp at a
  have k : Gap (frame x (8*(m-1))) j 8 := by
    have a := shrink g (show 8*(m-1)≤8*m by omega)
    rwa [show 8*m-8*(m-1)=8 by omega] at a
  have u := h.wait (m-1) (fun i l r => g i l (by omega))
  have f := (u.advance k).2.1
  rw [←add,show 8*(m-1)+7=s by omega] at f
  exact f hit.1

theorem silent (h : ∀ i>j, x i=false) (t : Nat) : ¬Signal (frame x t) j := by
  rintro ⟨_,u⟩
  have b (k : Int) (a : j<k) (u : k<j+4) : frame x t k=false :=
    empty_cone (t:=t+2) (fun i p _ => h i p) a (by omega)
  rw [b _ (by omega) (by omega),b _ (by omega) (by omega),b _ (by omega) (by omega)] at u
  simp at u

end Rule30.HeadDispatch
