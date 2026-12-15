import Rule30.TwoColumnFinite

/-!
For this compilation a valid cutoff on even one row would bound
the first halt times of *all* tables and operand pairs of that
size. The 13-tick stage delimiter makes occupied slots visible
even for programs which never use them.
-/
namespace Rule30.Two.Column.Path
open Reach
open Ray (Table Label State)
variable {m : Nat}

def complete (q : Label m) (b k : Nat) :=
  ∀ (p : Table m) (s : State m), s.pc=q → covers s b →
    ∀ h, First.atStep p s h → h<k

theorem occupied (q : Label m) (b h : Nat) :
    batch q b h≠[] ↔ ∃ (p : Table m) (s : State m),
      s.pc=q ∧ covers s b ∧ First.atStep p s h := by
  constructor
  · intro f
    obtain ⟨w,u⟩ := List.exists_mem_of_ne_nil _ f
    obtain ⟨v,g⟩ := List.mem_filter.mp u
    obtain ⟨x,l,y,r,a⟩ := allowed_iff.mp g
    obtain ⟨p,z⟩ := First.Resident.accepted_by (s:=⟨q,x,y⟩) v a
    exact ⟨p,⟨q,x,y⟩,rfl,⟨l,r⟩,(First.batch_eval _ _ _).mp (List.any_eq_true.mpr ⟨w,v,z⟩)⟩
  rintro ⟨p,s,rfl,c,g⟩ e
  obtain ⟨w,v,_⟩ := (exists_iff p c).mpr g
  rw [e] at v
  contradiction

theorem last (q : Label m) (b k : Nat) :
    complete q b k ↔ ∀ h, k≤h → batch q b h=[] := by
  constructor
  · intro g h l
    by_cases e : batch q b h=[]
    · exact e
    obtain ⟨p,s,a,u,v⟩ := (occupied q b h).mp e
    exact False.elim (Nat.not_lt_of_ge l (g p s a u h v))
  intro g p s e v h u
  apply Nat.lt_of_not_ge
  intro l
  exact (occupied _ _ _).mpr ⟨p,s,e,v,u⟩ (g h l)

variable (p : Table m) (s : State m) (b : Nat)

theorem first_zero {h : Nat} (e : batch s.pc b h≠[]) :
    run (initial p s b) (tick s.pc b h) 0=false := by
  have l := List.length_pos_iff.mpr e
  have a := active s.pc b h 0 l
  rw [Nat.add_zero] at a
  rw [initial,tick,← Nat.add_zero (13*_)]
  rw [Column.read _ _ _ (by decide),input,a]
  rfl

theorem forced_tail (k : Nat)
    (v : ∀ t, tick s.pc b k≤t → run (initial p s b) t 0=true) :
    complete s.pc b k := by
  rw [last]
  intro h l
  by_cases e : batch s.pc b h=[]
  · exact e
  have z := mono s.pc b l
  have x := v (tick s.pc b h) (by unfold tick;omega)
  rw [first_zero p s b e] at x
  contradiction

theorem cut (k : Nat) :
    Stream.encode.row (code p s b (count s.pc b k))=initial p s b ↔ complete s.pc b k := by
  constructor
  · intro e
    apply forced_tail p s b
    intro t l
    rw [← e,(Stream.stream _).2,List.getElem?_eq_none (by
      rw [code,bits,List.length_map,List.length_range]
      exact l)]
    rfl
  intro g
  rw [last] at g
  apply implemented
  intro i l
  obtain ⟨j,a,c⟩ := locate s.pc b i
  have u : k≤j := by
    by_cases e : j<k
    · have := mono s.pc b (i:=j+1) (j:=k) (by omega)
      omega
    omega
  have v := blank s.pc b j
  rw [more,g _ u,List.length_nil] at c
  rw [g _ u,List.length_nil,Nat.add_zero] at v
  rw [input,show i=count s.pc b j by omega,v]
  rfl

theorem clock_bound {k : Nat} (e : complete s.pc b k) (c : covers s b) :
    Halts (step p) (stopped p) s ↔ ∃ i, i<k ∧ stopped p (iterateSource (step p) s i) := by
  constructor
  · rintro ⟨h,g⟩
    obtain ⟨i,_,r⟩ := (First.early p s h).mpr ⟨h,Nat.le_refl _,g⟩
    exact ⟨i,e p s rfl c i r,r.1⟩
  exact fun ⟨i,_,g⟩ => ⟨i,g⟩

end Rule30.Two.Column.Path
