import Rule30.TrackChimeFabricLoader

/-! A fixed finite processor. Each activation consumes a raw comparison
flag and a single message from the previous tick. The preloaded
processor chooses between a pair of small filters and a full writer. -/
namespace Rule30.TrackChime.Fabric
open HiddenTile.Ivy.Fifo (Word cursor)
set_option Elab.async false
set_option maxHeartbeats 400000

abbrev Memory (p : CTS.Program) := Sum (Pair × Counter × Counter) (Register p)

def compute {p : CTS.Program} (r : Memory p) (color : Fin 3) (g : Sieve.Flag)
    (z : Port p) : Memory p × Port p × Bool :=
  match r with
  | .inl (a,c,d) =>
    let b := pulse a.1 c z.1
    (.inl (a,advance c z.1,advance d b),(pulse a.2 d b,z.2),false)
  | .inr s => (.inr (cycle s color g z),outlet s color g z,alarm s color g z)

variable (p : CTS.Program) (w : Word)

def format (u : Nat) : Memory p :=
  if u<Divider.origin p w then .inl (lay (Divider.parts p w) u,zero,zero)
  else .inr (fresh p)

def memory (n u : Nat) : Memory p :=
  if u<Divider.origin p w then
    let a := lay (Divider.parts p w) u
    let f := partialWire (Divider.parts p w) u
    .inl (a,sectionAt f n,sectionAt (byPart a.1 f) n)
  else .inr (frozen p w u (input p w u) n)

def sound (n u : Nat) :=
  if u<Divider.origin p w then false else Divider.ring p w u (input p w u) n

theorem firstRay (u : Nat) : memory p w 0 u=format p w u := by
  simp only [memory,format,startCounter,reset]

theorem computed (n u : Nat) :
    compute (memory p w n u) (Sieve.residue (Sieve.rim p w)) (Sieve.lamp p w n u)
      (port (input p w u) n)=
    (memory p w (n+1) u,port (input p w (u+1)) n,sound p w n u) := by
  by_cases b : u<Divider.origin p w
  · rw [early p w (Nat.le_of_lt b),early p w (show u+1≤Divider.origin p w from b)]
    simp only [memory,if_pos b,compute,port,passed,timer,sound,two]
  obtain ⟨j,h⟩ := Nat.exists_eq_add_of_le (show Divider.origin p w≤u by omega)
  have t : input p w (u+1)=Divider.shift p w u (input p w u) := by
    rw [h,Nat.add_assoc,late,late,Divider.link]
  simp only [memory,if_neg b,compute,t,timed,send,notify,sound]

theorem sent (n u : Nat) :
    sound p w n u=true ↔
      ∃j,u=Divider.origin p w+j ∧ Divider.outgoing p w j n=true := by
  by_cases b : u<Divider.origin p w
  · rw [sound,if_pos b]
    constructor
    · intro h;contradiction
    rintro ⟨_,h,_⟩;omega
  obtain ⟨j,h⟩ := Nat.exists_eq_add_of_le (show Divider.origin p w≤u by omega)
  rw [sound,if_neg b,h,late]
  constructor
  · exact fun e => ⟨_,rfl,e⟩
  rintro ⟨k,l,d⟩
  rw [show k=j by omega] at d
  exact d

end Rule30.TrackChime.Fabric
