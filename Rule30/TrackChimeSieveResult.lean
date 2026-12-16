import Rule30.TrackChimeSieveField

/-! At any selected opening the expiring flag already identifies
the symbol, without waiting for a second or third sample. Flags
also expire at many unrelated locations. Picking the openings is
essential. -/
namespace Rule30.TrackChime.Sieve
open HiddenTile.Ivy.Fifo (Word line)
open Short (Choices)
set_option Elab.async false
set_option maxHeartbeats 300000

def symbol (h k : Fin 3) : Option Bool :=
  if k=h then none else some (k==h+1)

theorem rotation (d i : Nat) (b : Option Bool) :
    symbol (residue d) (residue (d+7+3*i+Ray.depth b))=b := by
  cases b with
  | none =>
    have e : residue (d+7+3*i+Ray.depth none)=residue d := by
      apply Fin.ext
      simp only [residue,Ray.depth];omega
    simp [symbol,e]
  | some b =>
    cases b <;> apply Option.ext <;> simp [symbol,Fin.ext_iff,residue,Ray.depth,Fin.add_def] <;> omega

variable (p : CTS.Program) (w : Word) (c : Choices) (i : Nat)

def index := base p w i+Ray.depth (line p w i).head?
def duration := (field p w).distance (index p w i)
def lamp (n u : Nat) := state (Cone.row p w) (rim p w) n u
def output (n u : Nat) := symbol (residue (rim p w)) (lamp p w n u).label

theorem exponent :
    ∃a,Ray.launchAt p w c i=2^index p w i*a ∧ a%2=1 := by
  let z := Cone.digit (line p w i)+80*c.one i+4
  let d := Ray.depth (line p w i).head?
  have v : ∃a,z=2^d*a ∧ a%2=1 := by
    have g := Nat.mod_add_div z (2^(d+1))
    have f : z%2^(d+1)=2^d := Ray.digit _ _
    rw [f,Nat.pow_succ,Nat.mul_assoc] at g
    refine ⟨1+2*(z/2^(d+1)),?_,by omega⟩
    rw [Nat.mul_add,Nat.mul_one]
    exact g.symm
  obtain ⟨a,r,b⟩ := v
  refine ⟨a,?_,b⟩
  rw [Ray.launchAt,Cone.left,Cone.start,Cone.stamp _ _ (Cone.ready p w c i),
    Cone.epoch,Nat.mul_comm (80*c.one i),Nat.mul_comm 4,←Nat.mul_add,←Nat.mul_add,
    scale,index,Nat.pow_add,Nat.mul_assoc]
  exact congrArg (Nat.mul _) r

theorem report (u : Nat) :
    (lamp p w (Ray.launchAt p w c i) u).expired=true ↔ u=duration p w i ∧
      output p w (Ray.launchAt p w c i) u=(line p w i).head? := by
  obtain ⟨a,h,v⟩ := exponent p w c i
  have f := label (unit p w) h v u
  have e := expired (u:=u) (unit p w) h v
  constructor
  · intro z
    obtain ⟨l,r⟩ := f.mp z
    change (lamp p w (Ray.launchAt p w c i) u).label=_ at r
    rw [output,r]
    exact ⟨l,rotation _ _ _⟩
  exact fun z => e.mpr z.1

def alarm := ∃u,
  (lamp p w (Ray.launchAt p w c i) u).expired=true ∧
  (lamp p w (Ray.launchAt p w c i) u).label=residue (rim p w)

theorem terminal : alarm p w c i ↔ line p w i=[] := by
  have r (u : Nat) :
      (lamp p w (Ray.launchAt p w c i) u).label=residue (rim p w) ↔
      output p w (Ray.launchAt p w c i) u=none := by simp [output,symbol]
  obtain ⟨a,h,v⟩ := exponent p w c i
  have t : (lamp p w (Ray.launchAt p w c i) (duration p w i)).expired=true :=
    (expired (unit p w) h v).mpr rfl
  constructor
  · rintro ⟨u,f,g⟩
    have z := ((report p w c i u).mp f).2.symm.trans ((r u).mp g)
    cases b : line p w i <;> simp [b] at z ⊢
  intro z
  refine ⟨_,t,(r _).mpr ?_⟩
  rw [((report p w c i _).mp t).2,z];rfl

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem universal :
    (∃i,alarm Penta.Fixed.source (Penta.Fixed.input q s) c i) ↔
      Halts (Two.step q) (Two.stopped q) s := by
  apply Iff.trans _ (Penta.Fixed.correct q s)
  exact exists_congr fun j => terminal Penta.Fixed.source (Penta.Fixed.input q s) c j

end Rule30.TrackChime.Sieve
