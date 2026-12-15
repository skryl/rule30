import Rule30.QuickStopBeatInput

/-! The ordinary rule writes one. The second rule writes 100
or 101 depending on just one header cell. With 101 the queue
keeps writing forever but never contains two consecutive zeros. -/
namespace Rule30.Quick.Stop.Free.Port.Beat
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Mode

def reserved (w : Word) := ∃ u v : Word,w=u++true::false::false::v
def separated (w : Word) := ∀ u v : Word,w≠u++false::false::v

private theorem suffix {b : Bool} {w : Word} (h : separated (b::w)) :
    separated w := fun u v g => h (b::u) v (by rw [g];rfl)

private theorem head {w : Word} (h : separated w) : separated (true::w) := by
  rintro (_|⟨a,u⟩) v g
  · simp at g
  exact h _ _ (List.cons.inj g).2

private theorem tail {w : Word} (h : separated w) : separated (false::true::w) := by
  rintro (_|⟨a,u⟩) v g
  · simp at g
  exact head h _ _ (List.cons.inj g).2

private theorem attach {x : Word} (w : Word) (h : separated w) (g : separated x) :
    separated (w++true::x) := by
  induction w with
  | nil => exact head g
  | cons a u ih =>
    have z := ih (suffix h)
    rintro (_|⟨b,v⟩) y e
    · cases u with
      | nil => simp at e
      | cons d v =>
        have q := (List.cons.inj e).1
        have r := (List.cons.inj (List.cons.inj e).2).1
        exact h [] v (by rw [q,r];rfl)
    exact z _ _ (List.cons.inj e).2

private theorem blank : separated [] := by simp [separated]

private theorem next {c : CTS.Config (program loop)}
    (h : separated c.tape ∧ true∈c.tape) :
    separated (CTS.next c).tape ∧ true∈(CTS.next c).tape := by
  rcases c with ⟨i,_|⟨b,w⟩⟩
  · exact h
  change separated (b::w) ∧ true∈b::w at h
  have v := suffix h.1
  cases b
  · exact ⟨v,(List.mem_cons.mp h.2).resolve_left (by decide : true≠false)⟩
  by_cases e : i.val=0
  · change separated (w++_) ∧ true∈w++_
    simp only [program,e,if_true]
    exact ⟨attach w v blank,List.mem_append_right _ (by decide)⟩
  change separated (w++_) ∧ true∈w++_
  simp only [program,e,if_false,show lastBit loop=true from rfl]
  exact ⟨attach w v (tail blank),List.mem_append_right _ (by decide)⟩

theorem preserved (i : Nat) :
    separated (current loop i).tape ∧ true∈(current loop i).tape := by
  induction i with
  | zero => exact ⟨head blank,by decide⟩
  | succ i ih =>
    rw [current,Flare.Focus.Path.successor]
    exact next ih

theorem forever (i : Nat) :
    ¬CTS.halted (current loop i) ∧ ¬reserved (current loop i).tape := by
  obtain ⟨v,g⟩ := preserved i
  constructor
  · intro h
    rw [show (current loop i).tape=[] from h] at g
    contradiction
  rintro ⟨u,w,e⟩
  exact v (u++[true]) w (by rw [e,List.append_assoc];rfl)

theorem more (n : Nat) :
    ∃ i,n≤i ∧ ∃ w,(current loop i).tape=true::w ∧
       ((current loop (i+1)).tape=w++[true] ∨
        (current loop (i+1)).tape=w++[true,false,true]) := by
  suffices ∀ m i,(current loop i).tape.length<m →
      ∃ j,i≤j ∧ ∃ w,(current loop j).tape=true::w ∧
        ((current loop (j+1)).tape=w++[true] ∨
         (current loop (j+1)).tape=w++[true,false,true]) by
    exact this (_+1) n (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => intro i hi;omega
  | succ m ih =>
    intro i hi
    cases a : (current loop i).tape with
    | nil => exact False.elim ((forever i).1 a)
    | cons x u =>
      cases x
      · have v : (current loop (i+1)).tape=u := by
          rw [current,Flare.Focus.Path.successor,←current,CTS.next,a];rfl
        rw [a,List.length_cons] at hi
        obtain ⟨j,l,z⟩ := ih (i+1) (by rw [v];omega)
        exact ⟨j,by omega,z⟩
      refine ⟨i,Nat.le_refl _,u,a,?_⟩
      rw [current,Flare.Focus.Path.successor,←current,CTS.next,a]
      simp only [if_true,program,show lastBit loop=true from rfl]
      split
      · exact .inl rfl
      exact .inr rfl

theorem zeroEmpty (i : Nat) : (current zero (1+i)).tape=[] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [←Nat.add_assoc,current,Flare.Focus.Path.successor,←current,CTS.next,ih]
    exact ih

theorem detected (s : Mode) : (∃ i,reserved (current s i).tape) ↔ s=active := by
  refine ⟨?_,fun e => by subst s;exact ⟨2,[],[],rfl⟩⟩
  rintro ⟨i,g⟩
  cases s with
  | active => rfl
  | loop => exact False.elim ((forever i).2 g)
  | zero =>
    cases i
    · obtain ⟨u,v,e⟩ := g
      change [false]=_ at e
      have h := congrArg List.length e
      simp at h;omega
    next i =>
      rw [Nat.add_comm,zeroEmpty] at g
      simp [reserved] at g

end Rule30.Quick.Stop.Free.Port.Beat
