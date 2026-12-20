import Rule30.HiddenFollowTallyRun

/-!
The sign of each enabled contribution depends on the current
physical register cell. Its contribution survives the next unary
update, including a clear or set that would erase the old bit.
-/
namespace Rule30.HiddenFollow.Phase.Tally
open Bridge (Arrival)
open Ruler (frame)

def assemble : List Job → List Section
  | [] => []
  | f::u => slot f++assemble u

def program (u : List Job) := assemble u++close

def result (d : Bool) : List Job → Bool
  | [] => d
  | f::u => result (f.op.apply d) u

def total (d : Bool) : List Job → Int
  | [] => 0
  | f::u => f.delta d+total (f.op.apply d) u

theorem bound (d : Bool) (u : List Job) :
    -(u.length:Int)≤total d u ∧ total d u≤u.length := by
  induction u generalizing d with
  | nil => simp [total]
  | cons f u ih =>
    have z := ih (f.op.apply d)
    have g : -1≤f.delta d ∧ f.delta d≤1 := by
      unfold Job.delta
      split <;> try split
      all_goals omega
    rw [List.length_cons,total]
    omega

theorem append (u v : List Job) :
    assemble (u++v)=assemble u++assemble v := by
  induction u with
  | nil => rfl
  | cons f u ih => rw [List.cons_append,assemble,assemble,ih,List.append_assoc]

theorem size (u v : List Section) : width (u++v)=width u+width v := by
  induction u with
  | nil => simp [width]
  | cons a u ih => rw [List.cons_append,width,ih,width,Nat.add_assoc]

theorem length (u : List Job) : width (program u)=12354*u.length+4983 := by
  induction u with
  | nil => rfl
  | cons f u ih =>
    rw [program,assemble,List.append_assoc,size,(effect f .base).1,List.length_cons]
    rw [program] at ih
    omega

variable {x : Row} {j : Int} {p t : Nat} {s : State} {u v : List Job}

theorem execute (h : Placed x j p (assemble u++program v)) (r : Arrival x j p s t) :
    ∃ z n, Arrival x (j-12354*↑u.length) (p+90*u.length) z n ∧
      Placed x (j-12354*↑u.length) (p+90*u.length) (program v) ∧
      Tap.value z=result (Tap.value s) u ∧
      ↑(n+mark z)+34*total (Tap.value s) u=↑(t+mark s:Nat)+(9260:Int)*↑u.length := by
  induction u generalizing j p s t with
  | nil =>
    refine ⟨s,t,?_⟩
    simpa [total,result] using And.intro r h
  | cons f u ih =>
    rw [assemble,List.append_assoc] at h
    obtain ⟨w,l,g,y,z⟩ := effect f s
    obtain ⟨k,m⟩ := h.travel r g
    rw [w,l] at k m
    obtain ⟨a,b,c,e,q,tick⟩ := ih m k
    rw [y] at q tick
    rw [List.length_cons,result,total,
      show j-12354*↑(u.length+1:Nat)=j-↑(12354:Nat)-12354*↑u.length by omega,
      show p+90*(u.length+1)=p+90+90*u.length by omega]
    exact ⟨a,b,c,e,q,by omega⟩

theorem observe (h : Placed x j p (program v)) (r : Arrival x j p s t) :
    frame x (t+mark s) (j-675)=Tap.value s := by
  cases v with
  | nil => exact Placed.raw (v:=[.panel .one]) h r
  | cons f v =>
    rw [program,assemble,slot] at h
    simp only [List.cons_append,List.nil_append] at h
    exact h.raw r

theorem terminal (h : Placed x j p (program [])) (r : Arrival x j p s t) :
    Arrival x (j-4983) (p+32) State.low (t+mark s+3242) := by
  obtain ⟨w,l,g,y,z⟩ := stop s
  have q : Placed x j p (close++[]) := by simpa [program,assemble] using h
  have b := (q.travel r g).1
  rw [w,l,y,z,←Nat.add_assoc] at b
  exact b

end Rule30.HiddenFollow.Phase.Tally
