import Rule30.DoubleTapePentParcel

/-! An append-only block layout for any sequence of finite words.
There is exactly one marked return per stage, including empty stages. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Parcel
set_option Elab.async false

abbrev Words := Nat → List Bool

def packs (w : List Bool) : List (List Bool) :=
  if w.length<12 then [w] else w.take 12::packs (w.drop 12)
termination_by w.length
decreasing_by rw [List.length_drop];omega

theorem shape (w : List Bool) :
    (packs w).flatten=w ∧ (packs w).length=w.length/12+1 ∧
    ∀ i (l : i<(packs w).length), (packs w)[i].length≤12 ∧
      ((packs w)[i].length<12 ↔ i+1=(packs w).length) := by
  rw [packs]
  split
  next e =>
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.length_cons,List.length_nil]
    refine ⟨trivial,by omega,?_⟩
    intro i l

    have : i=0 := by omega
    subst i
    simp [e,Nat.le_of_lt e]
  next e =>
    obtain ⟨a,b,c⟩ := shape (w.drop 12)
    rw [List.length_drop] at b
    simp only [List.flatten_cons,a,List.take_append_drop,List.length_cons]
    refine ⟨trivial,by omega,?_⟩
    intro i l
    cases i with
    | zero => rw [List.getElem_cons_zero,List.length_take];omega
    | succ i =>
      rw [List.getElem_cons_succ]
      have := c i (by omega)
      omega
termination_by w.length
decreasing_by rw [List.length_drop];omega

def tape (v : Words) : Nat → List (List Bool)
  | 0 => []
  | n+1 => tape v n++packs (v n)
def count (v : Words) (n : Nat) := (tape v n).length
def letters (v : Words) (n : Nat) := (tape v n).flatten
def payload (v : Words) (i : Nat) := (tape v (i+1))[i]?.getD []
def plan (v : Words) : Stream := fun i => block (payload v i)

variable {i j n : Nat} {v : Words}

theorem count_next (v : Words) (n : Nat) :
    count v (n+1)=count v n+(v n).length/12+1 := by
  rw [count,tape,List.length_append,(shape _).2.1,←Nat.add_assoc];rfl

theorem letters_next (v : Words) (n : Nat) :
    letters v (n+1)=letters v n++v n := by
  rw [letters,tape,List.flatten_append,(shape _).1];rfl

theorem later (v : Words) (l : i≤n) :
    ∃ a,tape v n=tape v i++a := by
  induction n with
  | zero => rw [show i=0 by omega];exact ⟨[],by simp⟩
  | succ n ih =>
    by_cases h : i=n+1
    · subst i;exact ⟨[],by simp⟩
    obtain ⟨a,e⟩ := ih (by omega)
    exact ⟨a++packs (v n),by rw [tape,e,List.append_assoc]⟩

theorem mono (v : Words) (l : i≤n) : count v i≤count v n := by
  obtain ⟨u,e⟩ := later v l
  rw [count,count,e,List.length_append]
  omega

theorem grows (v : Words) (l : i<n) : count v i<count v n := by
  have := mono v l
  rw [count_next] at this
  omega

theorem room (v : Words) (n : Nat) : n≤count v n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [count_next];omega

theorem stable (v : Words) (l : i<count v n) : payload v i=(tape v n)[i] := by
  have g : i<(tape v (i+1)).length := room v (i+1)
  rw [payload]
  change i<(tape v n).length at l
  rcases Nat.le_total n (i+1) with z|z
  · obtain ⟨u,e⟩ := later v z
    rw [e,List.getElem?_append_left l,List.getElem?_eq_getElem l]
    rfl
  obtain ⟨u,e⟩ := later v z
  rw [List.getElem?_eq_getElem g]
  simp only [e,List.getElem_append_left g,Option.getD_some]

theorem size (v : Words) (l : i<count v n) :
    (payload v i).length≤12 ∧
    ((payload v i).length<12 ↔ ∃ j,j<n ∧ i+1=count v (j+1)) := by
  induction n with
  | zero => simp [count,tape] at l
  | succ n ih =>
    by_cases a : i<count v n
    · obtain ⟨b,c⟩ := ih a
      refine ⟨b,?_⟩
      rw [c]
      constructor
      · exact fun ⟨j,u,w⟩ => ⟨j,by omega,w⟩
      rintro ⟨j,u,w⟩
      exact ⟨j,by by_cases z : j=n; · subst j;rw [count_next] at w;omega
                  omega,w⟩
    let k := i-count v n
    have z : k<(packs (v n)).length := by
      rw [(shape _).2.1]
      rw [count_next] at l
      unfold k;omega
    have r : payload v i=(packs (v n))[k] := by
      rw [stable v l]
      simp only [tape,List.getElem_append_right (Nat.le_of_not_gt a)]
      rfl
    obtain ⟨b,c⟩ := (shape (v n)).2.2 k z
    rw [r,c,(shape _).2.1]
    refine ⟨b,?_⟩
    constructor
    · intro w
      exact ⟨n,by omega,by rw [count_next];unfold k at w;omega⟩
    rintro ⟨j,u,w⟩
    by_cases eq : j=n
    · subst j;rw [count_next] at w;unfold k;omega
    have := mono v (show j+1≤n by omega)
    omega

theorem small (v : Words) (i : Nat) : (payload v i).length≤12 := (size v (room v (i+1))).1

theorem mixed (v : Words) : Tempo.Mixed (plan v) := by
  intro i
  rw [plan,cost (small _ _),width]
  split <;> unfold Tempo.Allowed <;> decide

theorem marked (v : Words) (l : i<count v n) :
    (plan v i).device.cost=35 ↔ ∃ j, j<n ∧ i+1=count v (j+1) := by
  rw [plan,cost (small _ _),width,←(size v l).2]
  have := small v i
  split <;> omega

theorem event (v : Words) (i : Nat) :
    (plan v i).device.cost=35 ↔ ∃ j,i+1=count v (j+1) := by
  rw [marked v (show i<count v (i+1) from room v _)]
  constructor
  · exact fun ⟨j,_,w⟩ => ⟨j,w⟩
  rintro ⟨j,w⟩
  exact ⟨j,by have := room v (j+1);omega,w⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Parcel
