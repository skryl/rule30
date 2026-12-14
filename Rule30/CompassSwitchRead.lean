import Rule30.CompassSwitchCarry
import Rule30.CompassDuplexRead

/-!
Recover arbitrary signed residues from literal observations of the
counter. Read the orientation and phase correction from the same
four-cell port that executes the walk. The only calibration runs
needed are nonnegative advances from the two seed rows.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Switch
open Ruler
open Arithmetic (Tape)
open Duplex (residue)

theorem page.preserve (b : Bool) (y : Int) (i : Nat) (m : Int) :
    ∀ j>ray b i, page b (y+↑(2^i:Nat)*m) j=page b y j := by
  intro j hj
  have step (z : Int) : page b (z+↑(2^i:Nat)) j=page b z j :=
    (jump b z i).2 j hj
  obtain ⟨n,rfl|rfl⟩ : ∃ n : Nat, m=↑n ∨ m= -↑n := ⟨_,Int.natAbs_eq m⟩
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [show (↑(n+1:Nat):Int)=↑n+1 by omega,Int.mul_add,Int.mul_one,
        ← Int.add_assoc,step,ih]
  induction n with
  | zero => simp
  | succ n ih =>
    let k := (↑(2^i:Nat):Int)
    have h := step (y+k*(-↑(n+1:Nat)))
    rw [show k*(-↑(n+1:Nat))=k*(-↑n)-k by
      rw [show -(↑(n+1:Nat):Int)= -↑n-1 by omega,Int.mul_sub,Int.mul_one],
      show y+(k*(-↑n)-k)+↑(2^i:Nat)=y+k*(-↑n) by unfold k;omega] at h
    rw [show -(↑(n+1:Nat):Int)= -↑n-1 by omega,Int.mul_sub,Int.mul_one]
    exact h.symm.trans ih

theorem page.normal (b : Bool) (y : Int) (w : Nat) (j : Int) (hj : ray b w<j) :
    page b y j=page b (residue y w) j := by
  rw [Duplex.residue.rank]
  have h := preserve b (y%↑(2^w:Nat)) w (y/↑(2^w:Nat)) j hj
  rwa [Int.emod_add_ediv] at h

abbrev Probe := Bool → Nat → Nat
def cells : Probe := fun _ _ => 0
def serial : Probe := index

def sense (p : Probe) (x : Row) (b : Bool) : Tape := fun i =>
  frame x (p b i) (ray b i)

def bit (p : Probe) (b : Bool) (y : Int) := sense p (page b y) b

theorem bit.flip (p : Probe) (b : Bool) (y : Int) (i : Nat) :
    bit p b (y+↑(2^i:Nat)) i=(!bit p b y i) := by
  have d := (front (jump b y i) (p b i)).1
  exact (show ∀ a b : Bool, a≠b → a=(!b) by decide) _ _ d

theorem bit.periodic (p : Probe) (b : Bool) (y : Int) (i : Nat) :
    bit p b y i=bit p b (residue y (i+1)) i := by
  have a := grows b i
  exact same (a:=ray b i) (fun j hj => page.normal b y (i+1) j (by omega))
    (p b i) _ (by omega)


theorem bit.forward (p : Probe) (b : Bool) (y : Int) (i : Nat) :
    bit p b y i=frame (seed b) (64*residue y (i+1)+p b i) (ray b i) := by
  rw [bit.periodic p b y i,add,← page.pos]
  rfl

def recover (p : Probe) (b : Bool) (u : Tape) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let y := recover p b u i
    if bit p b y i=u i then y else y+2^i

theorem recover.exact (p : Probe) (b : Bool) (y : Int) (u : Tape)
    (w : Nat) (h : ∀ i<w, u i=bit p b y i) :
    recover p b u w=residue y w := by
  induction w with
  | zero => simp [recover,residue]
  | succ i ih =>
    rw [recover,ih (fun j hj => h j (by omega)),h i (by omega),bit.periodic p b y i]
    rcases Duplex.residue.step y i with d|d
    · simp [d]
    rw [d,Int.natCast_add,bit.flip]
    simp

def capture (s : State) (n : Nat) (p : Probe) : Tape := fun i =>
  let t := 64*n+p (trend s) i
  run (install s) t (position s+t+ray (trend s) i)

theorem capture.raw (s : State) (n i : Nat) :
    capture s n cells i=run (install s) (64*n) (position s+↑(64*n:Nat)+ray (trend s) i) := by
  simp [capture,cells]

theorem capture.serial (s : State) (n i : Nat) :
    capture s n Switch.serial i=
      run (install s) (64*n+index (trend s) i) (position s+↑(64*n:Nat)+7) := by
  rw [capture]
  simp only [Switch.serial,ray]
  congr 1
  omega

theorem index.order (b : Bool) (i : Nat) : index b i<index b (i+1) := by
  have h := grows b i
  unfold ray at h
  omega

theorem capture.rank (s : State) (n w : Nat) (p : Probe) :
    recover p (trend s) (capture s n p) w=residue (Switch.rank s+↑n) w := by
  apply recover.exact
  intro i _
  simp only [capture,install,position,world.at,
    show 64*Switch.rank s+↑(64*n+p (trend s) i:Nat)+ray (trend s) i-64*Switch.rank s-
      ↑(64*n+p (trend s) i:Nat)=ray (trend s) i by omega,
    add,page.after,bit,sense]

def Port.trend (q : Port) := q.b ^^ (q.h && !q.c)
def Port.offset (q : Port) := if q.h then 3*q.c.toNat else 2-q.c.toNat

def decode (q : Port) (z w : Nat) :=
  orient q.trend (((z:Int)-q.offset)/2)%↑(2^w:Nat)

theorem decode.read (s : State) (w : Nat) :
    decode s.port (residue (rank s) (w+1)) w=s.y%↑(2^w:Nat) := by
  let p := (↑(2^w:Nat):Int)
  let m := rank s/(p*2)
  have a : rank s=2*orient (trend s) s.y+s.port.offset := by
    cases s with
    | mk h b y => cases h <;> rfl
  have e := Int.emod_add_ediv (rank s) (p*2)
  rw [Int.mul_comm p 2,Int.mul_assoc] at e
  have h : (rank s%(p*2)-(s.port.offset:Int))/2=orient (trend s) s.y-p*m := by
    unfold m
    rw [Int.mul_comm p 2]
    omega
  rw [decode,Duplex.residue.rank,Nat.pow_succ,Int.ofNat_mul]
  change orient (trend s) ((rank s%(p*2)-(s.port.offset:Int))/2)%p=s.y%p
  rw [h]
  cases u : trend s
  · rw [orient,orient,if_neg (by decide),if_neg (by decide),show -(-s.y-p*m)=s.y+p*m by omega,
      Int.add_mul_emod_self_left]
  rw [orient,orient,if_pos rfl,if_pos rfl,show s.y-p*m=s.y+p*(-m) by rw [Int.mul_neg];omega,
    Int.add_mul_emod_self_left]

theorem capture.read (s : State) (n w : Nat) (p : Probe) :
    let q := sample (run (install s) (64*n)) (position s+↑(64*n:Nat))
    decode q (recover p q.trend (capture s n p) (w+1)) w=
      (iterateSource next s n).y%↑(2^w:Nat) := by
  dsimp only
  rw [live,trajectory,show (locate (trend s) (Switch.rank s+↑n)).port.trend=trend s
    from locate.trend _ _,capture.rank]
  have a := decode.read (locate (trend s) (Switch.rank s+↑n)) w
  rw [locate.rank] at a
  exact a

end Rule30.Rotor.Front.Pair.Compass.Switch
