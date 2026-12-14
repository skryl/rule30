import Rule30.Quad.Stage

/-!
Compile a four-way signed comparison. Each incoming register chooses
its own counter. A zero count retains a chosen function of the input,
and a positive count selects a common fallback. The early branch uses
the same payload as the fourth punctual branch.
-/
namespace Rule30.Quad
namespace Test

def triple (as : List Sign) := as ++ as ++ as

theorem count_append (s : Q) (as bs : List Sign) :
    count s (as++bs) = count s as + count s bs := by
  induction as with
  | nil => simp [count]
  | cons a as ih => rw [List.cons_append,count,ih,count,Int.add_assoc]

private theorem copies (s : Q) (as : List Sign) :
    count s (triple as) = 3*count s as ∧ (triple as).length=3*as.length := by
  rw [triple,count_append,count_append,List.length_append,List.length_append]
  omega

theorem spacers (s : Q) (n : Nat) :
    finish s (List.replicate n .pad) = s ∧
    beats s (List.replicate n .pad) = n ∧ cells (List.replicate n .pad) = 20*n := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    rw [List.replicate_succ,finish,act,beats,act,units,cells_cons,width,ih.1,ih.2.1,ih.2.2]
    exact ⟨rfl,by omega,by omega⟩

def skew := weight [(1,false)] label

theorem skew_time (s : Q) :
    finish s skew = label s ∧
    (beats s skew : Int) = 149 + beats 0 (compile label) + (slot s:Int) - 32 := by
  obtain ⟨x,y,_⟩ := weighted s [(1,false)] label
  refine ⟨x,?_⟩
  rw [skew,y]
  simp only [count,List.length_cons,List.length_nil,effect,slot]
  split <;> simp <;> omega

def base (n : Nat) (f : Map) :=
  447*n + beats 0 (compile f) + 149 + beats 0 (compile label)

def turns (n : Nat) (f : Map) := base n f / 32
def pad (n : Nat) (f : Map) := nominal (turns n f) - base n f

def code (as : List Sign) (f : Map) :=
  (weight (triple as) f ++ skew) ++ List.replicate (pad as.length f) .pad

theorem timing (s : Q) (as : List Sign) (f : Map) :
    finish s (code as f) = label (f s) ∧
    (beats s (code as f) : Int) =
      ↑(32*turns as.length f + slot (f s)) + 3 * count s as ∧
    cells (code as f) = 8112*as.length + cells (compile f) + cells skew + 20*pad as.length f := by
  obtain ⟨a,b,c⟩ := weighted s (triple as) f
  obtain ⟨r,t,l⟩ := append (weight (triple as) f) skew s
  obtain ⟨w,z,v⟩ := append (weight (triple as) f ++ skew)
    (List.replicate (pad as.length f) .pad) s
  rw [a,(skew_time (f s)).1] at r
  rw [a] at t
  rw [r,(spacers _ _).1] at w
  rw [t,(spacers _ _).2.1] at z
  rw [l,c,(spacers 0 _).2.2] at v
  obtain ⟨s0,s1⟩ := copies s as
  rw [s1,s0] at b
  rw [s1] at v
  have k := (skew_time (f s)).2
  have p : base as.length f + pad as.length f = nominal (turns as.length f) := by
    unfold pad nominal turns
    omega
  unfold base at p
  unfold nominal at p
  rw [code,w,z,v]
  exact ⟨rfl,by omega,by omega⟩

def route (as : List Sign) (f : Map) (s : Q) :=
  if count s as = 0 then some (f s) else none

def make (as : List Sign) (f : Map) (valid : ∀ s, 0 ≤ count s as) : Stage where
  ops := code as f
  turns := turns as.length f
  key := 0
  route := route as f
  timing := by
    intro s
    obtain ⟨a,b,_⟩ := timing s as f
    rw [route]
    split
    · exact ⟨by omega,a⟩
    change launch _ ≤ _
    have := valid s
    have lo : 31 ≤ slot (f s) := by unfold slot;split <;> decide
    unfold launch nominal
    omega

theorem answer (as : List Sign) (f : Map) (valid : ∀ s, 0 ≤ count s as) (s : Q) :
    (make as f valid).result s = if count s as = 0 then f s else 0 := by
  simp only [Stage.result,Stage.value,make,route]
  split <;> rfl

theorem shape (as bs : List Sign) (f : Map) (va : ∀ s, 0 ≤ count s as)
    (vb : ∀ s, 0 ≤ count s bs) (eq : as.length = bs.length) :
    (make as f va).duration = (make bs f vb).duration ∧
    (make as f va).room = (make bs f vb).room := by
  simp only [Stage.duration,Stage.delay,Stage.room,box,make,(timing 0 as f).2.2,
    (timing 0 bs f).2.2,eq,and_self]

end Test
end Rule30.Quad
