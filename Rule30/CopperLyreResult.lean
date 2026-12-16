import Rule30.CopperLyreTower

/-! Stationary site 2 reports exactly the existence of an authentic generated flag. These special source inputs reduce to a first-high test. Their wave is input-launched. -/
namespace Rule30.Copper.Lyre
open Rotor.Front.Pair.Compass
open Queue.Flare
open Queue.Flare.Drift
open Queue.Flare.Drift.Meet
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Center.Reverse (word)
set_option Elab.async false

variable {w u : Word} {i j D : Nat}

def alarm (x : Row) := ∃t,double (trace x 2) t
def raw (x : Row) := ∃i,record x 0 i=150

/-- Exactly the same fixed stationary detector works for every choice of padding. -/
theorem sound (w : Word) (D : Nat) :
    ((∃i,Mark w i) ↔ alarm (bank D w)) ∧
    ((∃i,Mark w i) ↔ raw (bank D w)) := by
  rcases casesWord w with h|⟨j,u,e⟩
  · have g : ¬∃i,Mark w i := by rw [h];rintro ⟨i,f⟩;exact absent _ _ f
    have z : bank D w=bare := by rw [h];exact motionless _ _
    rw [z]
    constructor
    · exact iff_of_false g (fun ⟨t,a⟩ => Mill.Socket.Quiet.absent Mill.Socket.neutral t a)
    exact iff_of_false g (by rintro ⟨i,a⟩;rw [plain] at a;contradiction)
  have m : ∃i,Mark w i := ⟨_,(onset e).1⟩
  have a := transmit D e
  exact ⟨iff_of_true m ⟨_,a.arrives.first.1⟩,
    iff_of_true m ⟨D+j+1,marked a (by omega) (by omega)⟩⟩

theorem correct (w : Word) :
    ((∃i,Mark w i) ↔ alarm (board w)) ∧ ((∃i,Mark w i) ↔ alarm (long w)) :=
  ⟨(sound w (2*w.length)).1,(sound w (budget w.length)).1⟩

theorem firstHead (e : w=zeros j++true::u) :
    let n := w.length
    let p := 2*n+j+1
    Mark w (n+j) ∧ (∀k<n+j,¬Mark w k) ∧
    (∀k≤j,Reads w n (n+k) ∧ Reads w 0 (2*n+k)) ∧
    Mark w (2*n+j) ∧ record (board w) 0 p=150 ∧
    (∀i<p,record (board w) 0 i=124) ∧
    First (double (trace (board w) 2)) (endTime p) := by
  have h := onset e
  have c := later e
  have s := choose e
  refine ⟨h.1,h.2,?_,c.1,marked s (by omega) (by omega),
    fun i l => ordinary s (by omega),s.arrives.first⟩
  intro k l
  rcases Nat.lt_or_eq_of_le l with a|rfl
  · exact earlier e a
  exact c.2

/-- Through every covered generation, the next two flags share a parent. -/
theorem lineageStep (e : w=zeros j++true::u) (k : Nat) :
    ∃v y,source w (start w k+j)=CTS.initial table (flag++v) ∧
      source w (start w k+j+1)=CTS.initial table (v++(flag++flag)) ∧
      source w (start w (k+1)+j)=CTS.initial table (flag++flag++y) := by
  obtain ⟨u',t⟩ := lineage e k
  obtain ⟨v,a,b⟩ := parent t
  obtain ⟨y,c⟩ := twins t
  rw [regenerated] at a
  rw [Nat.add_assoc,regenerated] at b
  rw [second] at c
  refine ⟨v,y,?_,?_,?_⟩
  · rw [sweepAgain,a]
  · rw [Nat.add_assoc,sweepAgain,b]
  rw [sweepAgain,level,rewrite,c]

theorem unbounded (B : Nat) :
    ∃w, B<w.length ∧ (∀k≤B, ∃r i,Mark w i ∧ Matches (long w) w r i ∧
      record (long w) r (i+1)=150 ∧ B<i ∧ i=start w k+B ∧
      Quiet (after (long w) r (i+1))) ∧ alarm (long w) := by
  let w := zeros B++[true]
  have e : w=zeros B++true::[] := rfl
  have z := limits e
  refine ⟨w,z,?_,(correct w).2.mp ⟨_,(onset e).1⟩⟩
  intro k h
  have f := repeated e (k:=k) (by omega)
  have p : 0<start w k := by
    cases k
    · rw [start];omega
    · rw [start];have g := (limit w ‹Nat›).1;omega
  exact ⟨_,_,f.2.1,f.1 _ (Nat.le_refl _),f.2.2.1,by omega,rfl,f.2.2.2.2.2.1⟩

end Rule30.Copper.Lyre
