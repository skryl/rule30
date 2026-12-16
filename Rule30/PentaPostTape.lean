import Rule30.PentaPost

/-! For a blank east half-line, any prescribed infinite site-zero
stream determines exactly one west preparation. Its tail is periodic
precisely when the decoded raw bits are eventually periodic. -/
namespace Rule30.Penta.Post
set_option Elab.async false
variable {x : Row} {q : Signal}

def word (q : Signal) (d : Nat) := read q d 0
def install (q : Signal) : Row := fun i => if 0<i then false else word q (-i).toNat

theorem word_at (e : Clear x) (d : Nat) : word (trace x) d=x (-↑d) := by
  rw [word,exact e]
  simp [run]

theorem blank (q : Signal) : Clear (install q) := fun _ h => if_pos h

theorem west (q : Signal) (d : Nat) : install q (-↑d)=word q d := by
  simp [install]

theorem recover (e : Clear x) : install (trace x) = x := by
  funext i
  by_cases g : 0<i
  · exact ((blank _ ) _ g).trans (e i g).symm
  have h : i = -↑(-i).toNat := by omega
  rw [h,west,word_at e]

theorem realizes (q : Signal) : trace (install q) = q := by
  funext d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    have a := word_at (blank q) d
    rw [west,word,word,read,read,causal ih,Bool.xor_left_inj] at a
    exact a

theorem unique (e : Clear x) : trace x = q ↔ x=install q := by
  constructor
  · rintro rfl
    exact (recover e).symm
  rintro rfl
  exact realizes _

def Periodic (x : Row) := ∃b p : Nat, 0<p ∧ ∀d≥b, x (-↑(d+p))=x (-↑d)
def Bounded (x : Row) := ∃b : Nat, ∀d≥b, x (-↑d)=false

theorem tails (q : Signal) :
    (∃x, Clear x ∧ trace x=q ∧ Periodic x) ↔
      ∃b p : Nat, 0<p ∧ ∀d≥b, word q (d+p)=word q d := by
  constructor
  · rintro ⟨x,e,a,b,p,h,v⟩
    refine ⟨b,p,h,fun d g => ?_⟩
    rw [←a,word_at e,word_at e]
    exact v _ g
  rintro ⟨b,p,h,v⟩
  exact ⟨install q,blank _,realizes _,b,p,h,fun d g => by rw [west,west,v d g]⟩

theorem finite (q : Signal) :
    (∃x, Clear x ∧ trace x=q ∧ Bounded x) ↔ ∃b : Nat, ∀d≥b, word q d=false := by
  constructor
  · rintro ⟨x,e,a,b,v⟩
    refine ⟨b,fun d g => ?_⟩
    rw [←a,word_at e]
    exact v _ g
  rintro ⟨b,v⟩
  exact ⟨install q,blank _,realizes _,b,fun d g => by rw [west,v d g]⟩

end Rule30.Penta.Post
