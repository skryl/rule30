import Rule30.MotorProgramCascadeData

/-! Finite checks for two consecutive operations and a one-cell intervention.
Both paths share the certificate for the first eighteen loop guards. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Program.Cascade
open Plan.Packed

def gates (e : Bool) := across (fun m j _ => value m j e)
def products (e : Bool) := across (fun m j c => result m j c e)
def memory := across (fun _ _ c => c)

/-- The intervention at site 155 changes bit 71 at pass 35. -/
def interim (e : Bool) :=
  if e then (after stamp 35) ^^^ (ones 256 <<< (256*71)) else after stamp 35

def saved (e : Bool) := moveWord (interim e)
def limit (e : Bool) := after (interim e) 13
def endWord (e : Bool) := moveWord (limit e)

/-- Even words cannot turn. End in the invariant class 2 modulo 4. -/
def evenUntil (z : Nat) : Nat → Bool
  | 0 => portion z 0 2 == solid 2 2
  | k+1 => (portion z 0 1 == solid 0 1) && evenUntil (moveWord z) k

structure Certificate (e : Bool) : Prop where
  returns : rounds stamp 18=true
  early : portion (interim e) 71 1=paint (gates e) 1 0 1
  frame : portion (saved e) 0 62=solid (Loop.frame 224) 62
  retained : portion (saved e) 63 1=paint (gates e) 1 0 1
  combined : portion (saved e) 79 1=paint (products e) 1 0 1
  third : portion (saved e) 88 1=paint memory 0 1 1
  failure : portion (moveWord (saved e)) 54 8=paint (gates e) 133 101 8
  passes : quiet (interim e) 13=true
  even : portion (limit e) 0 1=solid 0 1
  direction : portion (endWord e) 0 1=paint (products e) 1 0 1
  column : samples (cone (endWord e)) 308=paint (products e) highTrace lowTrace 309
  noTurn : evenUntil (moveWord (endWord e)) 4=true

def valid (e : Bool) :=
  (rounds stamp 18 &&
   (portion (interim e) 71 1 == paint (gates e) 1 0 1) &&
   (portion (saved e) 0 62 == solid (Loop.frame 224) 62) &&
   (portion (saved e) 63 1 == paint (gates e) 1 0 1) &&
   (portion (saved e) 79 1 == paint (products e) 1 0 1) &&
   (portion (saved e) 88 1 == paint memory 0 1 1) &&
   (portion (moveWord (saved e)) 54 8 == paint (gates e) 133 101 8) &&
   quiet (interim e) 13 &&
   (portion (limit e) 0 1 == solid 0 1) &&
   (portion (endWord e) 0 1 == paint (products e) 1 0 1) &&
   (samples (cone (endWord e)) 308 == paint (products e) highTrace lowTrace 309) &&
   evenUntil (moveWord (endWord e)) 4)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 10000000 in
private theorem checked : ∀ e : Bool, valid e=true := by decide +kernel

theorem certificate (e : Bool) : Certificate e := by
  have ok := checked e
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,f⟩,g⟩,h⟩,i⟩,j⟩,k⟩,l⟩,n⟩ := ok
  exact ⟨a,b,c,d,f,g,h,i,j,k,l,n⟩

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Program.Cascade
