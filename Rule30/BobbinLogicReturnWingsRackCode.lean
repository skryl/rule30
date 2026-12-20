import Rule30.BobbinLogicReturnWingsRackShift

/-! A controller depends on the number of surviving lanes and both
possible successor codes. No register value or bit enters its compiler.
A weaker test for hand-designed controllers follows separately. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack.Shift
open HiddenTile.Ivy.Fifo (Word takeOne)
set_option Elab.async false

def put (w : Tape) (f : Code) : Code
  | 0 => w
  | n+1 => f n

def build (front : Bool) (p : Bool → Tape) (f : Bool → Code) (a : Bool → Data) :
    Nat → Code
  | 0 => put (stop 0 front (fun b => ⟨0,p b ++ closeAt front (chain front (f b) (a b))⟩))
      (fun _ => [])
  | n+1 => put (gap 0 front (fun b => p b ++ openAt front b))
      (build false (fun b => past front (f b)) (fun b => next (f b)) a n)

theorem laid (front : Bool) (p : Bool → Tape) (f : Bool → Code) (a : Bool → Data)
    (xs : Data) :
    let c := build front p f a xs.length
    lay 0 front (plan front p f a xs)=c 0 ++ chain false (next c) xs := by
  induction xs generalizing front p f with
  | nil =>
    dsimp only
    rw [chain,List.append_nil]
    rfl
  | cons n xs ih =>
    dsimp only
    rw [plan,lay,ih,List.append_assoc,List.length_cons,build,chain]
    rfl

def prepare (n : Nat) (f : Bool → Code) (a : Bool → Data) :=
  build true (fun _ => []) f a n

theorem writes {x : Nat} {b : Bool} (h : Hits 0 x b) (xs : Data)
    (f : Bool → Code) (a : Bool → Data) :
    turns (deck (prepare xs.length f a) (x::xs)) 32=
      deck (f b) (xs.map (advance b) ++ a b) := by
  have g := move h f a xs
  rw [board,laid] at g
  exact g

def symbol (b : Bool) := if b then 5 else 2
def fresh (w : Word) : Data := w.map symbol
def bit (n : Nat) : Bool := n%5==0
def valid (xs : Data) : Prop := ∀x∈xs,x%5=0 ∨ x%5=2
def decode (xs : Data) : Word := xs.map bit
def add (w : Word) (b : Bool) : Data := if b then fresh w else []
def step (w : Word) : Data → Data
  | [] => []
  | x::xs => xs.map (advance (bit x)) ++ add w (bit x)

theorem freshValid (w : Word) : valid (fresh w) := by
  intro x h
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  cases b <;> decide

theorem restored (w : Word) : decode (fresh w)=w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change bit (symbol b)::decode (fresh w)=_
    rw [ih,show bit (symbol b)=b by cases b <;> rfl]

theorem advanced (b : Bool) (n : Nat) : advance b n %5=n%5 := by
  cases b <;> simp [advance] <;> omega

theorem headBit {x : Nat} {xs : Data} (e : valid (x::xs)) : Hits 0 x (bit x) := by
  have q := e x (by simp)
  rcases q with h|h <;> simp [Hits,count,bit,h,low] <;> omega

theorem nextValid {xs : Data} (e : valid xs) (w : Word) : valid (step w xs) := by
  cases xs with
  | nil => simp [valid,step]
  | cons x xs =>
    intro y h
    rw [step,List.mem_append] at h
    rcases h with h|h
    · obtain ⟨n,u,rfl⟩ := List.mem_map.mp h
      rw [advanced]
      exact e _ (List.mem_cons_of_mem x u)
    unfold add at h
    split at h
    · exact freshValid w y h
    · contradiction

theorem decoded (xs : Data) (w : Word) : decode (step w xs)=takeOne w (decode xs) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have e : bit ∘ advance (bit x)=bit := by
      funext n
      simp [bit,advanced]
    rw [step,decode,List.map_append,List.map_map,e]
    change decode xs ++ decode (add w (bit x))=takeOne w (bit x::decode xs)
    cases bit x <;> simp [takeOne,add,restored,show decode []=[] from rfl]

def tag (n : Nat) (w : Word) (f : Bool → Code) := prepare n f (add w)

theorem tick {x : Nat} {xs : Data} (e : valid (x::xs)) (w : Word) (f : Bool → Code) :
    turns (deck (tag xs.length w f) (x::xs)) 32=deck (f (bit x)) (step w (x::xs)) :=
  writes (headBit e) xs f (add w)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack.Shift
