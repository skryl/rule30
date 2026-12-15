import Rule30.CompassBellCrestTempoFieldCarryCard

/-! Any finite card list, without intermediate selectors or
command dates in the preparation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry

def station (n : Nat) := 10+1112*n
def endBit (n : Nat) := Key.tap (station n)
def key (n : Nat) := Key.destination (fun _ => false) 0 (station n) true
def slot (n : Nat) (u : List Card) := endBit n+1181*↑u.length
def build (n : Nat) : List Card → Row
  | [] => key n
  | c::cs => prepare (slot n (c::cs)) c (build n cs)
def eval : List Card → Bool → Bool
  | [],a => a
  | c::cs,a => eval cs (c.output a)
def time (u : List Card) := 1668*u.length
def Ready (x : Row) (n : Nat) (u : List Card) (a : Bool) :=
  State x (slot n u) a (build n u)
def End (x : Row) (n : Nat) (a : Bool) :=
  Key.Open x (station n) true ∧ x (endBit n)=a

variable {x : Row} {a : Bool} {c : Card} {u v : List Card} {n : Nat}

theorem tapPosition (n : Nat) : endBit n=159+14456*↑n := by
  unfold endBit station Key.tap Key.address gate
  omega

theorem opening (n : Nat) : Key.Open (key n) (station n) true := by
  have h := Key.opens (fun _ => false) 0 (station n) true
  rwa [(Key.reaches ..).1] at h

theorem guard (n : Nat) : key n (endBit n-1)=false := by
  rw [key,Key.destination,if_neg (by unfold endBit Key.tap;omega),
    if_pos (by unfold endBit;omega),
    show (endBit n-1-Key.address (station n)).toNat=16 by unfold endBit Key.tap;omega]
  decide +kernel

theorem prior (n : Nat) (c : Card) (v : List Card) :
    slot n (c::v)-1181=slot n v := by unfold slot;rw [List.length_cons];omega

theorem shielded (n : Nat) (v : List Card) : build n v (slot n v-1)=false := by
  cases v with
  | nil => simp only [build,slot,List.length_nil,Int.natCast_zero,Int.mul_zero,Int.add_zero,guard]
  | cons c cs => rw [build,prepare.shield]

theorem installed (h : Ready x n (c::u) a) :
    State x (slot n (c::u)) a (prepare (slot n (c::u)) c (build n u)) := by
  rwa [Ready,build] at h

theorem Ready.changed (h : Ready x n (c::u) a) (e f : Bool) :
    Ready (trial x (slot n (c::u)) a e f) n u (c.changed a e f) := by
  have g := (installed h).output (by
    rw [show slot n (c::u)-1182=slot n u-1 by have := prior n c u;omega]
    exact shielded n u) e f
  rwa [prior] at g

theorem Ready.next (h : Ready x n (c::u) a) :
    Ready (run x 1668) n u (c.output a) := by
  have z := h.changed false false
  rwa [ordinary,Card.changed,Bool.xor_false,Bool.xor_false] at z

theorem Ready.prefix (v : List Card) (h : Ready x n (v++u) a) :
    Ready (run x (time v)) n u (eval v a) := by
  induction v generalizing x a with
  | nil => exact h
  | cons c v ih =>
    rw [List.cons_append] at h
    rw [show time (c::v)=1668+time v by unfold time;rw [List.length_cons];omega,
      run_add,eval]
    exact ih h.next

theorem Ready.finish (h : Ready x n u a) :
    End (run x (time u)) n (eval u a) := by
  have g := Ready.prefix (u:=[]) u (x:=x) (n:=n) (a:=a) (by rwa [List.append_nil])
  simp only [Ready,slot,build,List.length_nil,Int.natCast_zero,Int.mul_zero,Int.add_zero] at g
  exact ⟨Key.preserved (opening n) g.2,g.1⟩

theorem Ready.reached (h : Ready x n (u++c::v) a) :
    let z := run x (time u)
    let j := slot n (c::v)
    let r := eval u a
    z j=r ∧ Contacts (run z 1100) (j-1100) r c.fresh ∧
      run z 1100 (j-1063)=(!r) ∧
      (∀e,run (Duo.mark (run z 1100) (j-1063) e) (delay r) (j-1067+↑(delay r))=c.fresh) ∧
      run z 1668 (j-1181)=c.output r := by
  have g := h.prefix u
  have z := installed g
  dsimp only
  rw [prior]
  exact ⟨z.1,z.contacts,(z.cells false).1,fun e => (z.cells e).2,g.next.1⟩

theorem Ready.replay (h : Ready x n (u++c::v) a) (e f : Bool) :
    let z := run x (time u)
    let j := slot n (c::v)
    let r := eval u a
    let w := trial z j r e f
    w (j-1181)=c.changed r e f ∧ End (run w (time v)) n (eval v (c.changed r e f)) := by
  have g := (h.prefix u).changed e f
  dsimp only
  rw [prior]
  exact ⟨g.1,g.finish⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry
