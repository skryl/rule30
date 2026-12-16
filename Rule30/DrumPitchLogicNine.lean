import Rule30.DrumPitchLogicSupply

/-! Nine consecutive groups of six blocks. Every group offers two
fixed lamp samples. The western program chooses the phase response
and the position within each triple. No time mask at the reader. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Radix
open DrumMirror.Rail (Held)
open Penta
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

abbrev Mode := Fin 6
abbrev Side := Fin 3

structure Card where
  mode : Mode
  toggle : Bool
  side : Side

-- In order, skip, oneLow, oneHigh, choose, triple, stop.
def send (m : Mode) (u : Data) (i : Nat) :=
  front u && (m==4 ||
    (i==1 && rear u && (m==2 || m==3)) ||
    (i==2 && (m==5 || (!rear u && (m==1 || m==3)))))

def output (c : Card) (u : Data) (k : Nat) :=
  (k%3==c.side.val) && send c.mode u (k/3)
def flag (c : Card) (u : Data) (k : Nat) :=
  (k==0) && (c.mode==5) && front u && !rear u
def result (c : Card) (u : Data) := mk false (xor (rear u) (front u && c.toggle))

def sample (c : Card) (u : Data) (i : Nat) (v : Bool) :=
  (i%6 != 2 || v==output c u (i/6)) && (i%6 != 3 || v==flag c u (i/6))

-- The first command triple is the common socket door. Each following
-- five-bit field selects the next operation, least significant first.
def recipe (c : Card) : Nat := [
  0x1114542408421084210842108421084210842108421084210842108421084210841,
  0x1114542408421084210842108421084210842108421084210842108421084210841,
  0x1114542408421084210842108421084210842108421084210842108421084210841,
  0xa18844188421084210842108421084210842108421084210842108421084210841,
  0xa18844188421084210842108421084210842108421084210842108421084210841,
  0xa18844188421084210842108421084210842108421084210842108421084210841,
  0xa18842108421082210a23108421084210842108421084210842108421084210841,
  0xa188420884288c4210842108421084210842108421084210842108421084210841,
  0xa3a90a688421084210842108421084210842108421084210842108421084210841,
  0x440842108421084208868108421084210842108421084210842108421084210841,
  0x440842108221a04210842108421084210842108421084210842108421084210841,
  0x38888108421084210842108421084210842108421084210842108421084210841,
  0x85314b1084210842108421084210842108421084280c4210842108421084210841,
  0x85314b108421084210842108421084210a03108421084210842108421084210841,
  0x85314b1084210842108421084280c4210842108421084210842108421084210841,
  0xa188441884210842108421084210842108421084280c4210842108421084210841,
  0xa18844188421084210842108421084210a03108421084210842108421084210841,
  0xa188441884210842108421084280c4210842108421084210842108421084210841,
  0xa41c4210842108421088b1084210842108421084280c4210842108421084210841,
  0xa41c421084222c4210842108421084210a03108421084210842108421084210841,
  0xa41c8b1084210842108421084280c4210842108421084210842108421084210841,
  0x4408421084210842088681084210842108421084280c4210842108421084210841,
  0x440842108221a04210842108421084210a03108421084210842108421084210841,
  0x388881084210842108421084280c4210842108421084210842108421084210841,
  0x1114542408421084210968188421084210842108425a06210842108421084210968,
  0xa50988108276886210842108421084209da2188421084210842108276886210841,
  0x440888188421084210842108276886210842108421084209da2188421084210841,
  0xa50988108421084210968188421084210842108425a06210842108421084210968,
  0x714542408276886210842108421084209da2188421084210842108276886210841,
  0x44088b188421084210842108276886210842108421084209da2188421084210841,
  0xa50988108421084210963108421084210842108421084210842108421084212188,
  0xa509881084258c4210842108421084210842108421084210842108421084212188,
  0x4408d1188421084210842108421084210842108421084210842108421084212188,
  0x1114542408421084210963108421084210842108421084210842108421084212188,
  0x11145424084258c4210842108421084210842108421084210842108421084212188,
  0x44088b688421084210842108421084210842108421084210842108421084212188][6*c.mode.val+3*c.toggle.toNat+c.side.val]!

def unpack : Nat → Nat → Ops
  | 0,_ => []
  | k+1,r => ⟨r%32%18,by omega⟩ :: unpack k (r/32)

def ops (c : Card) := unpack 53 (recipe c)
def slot (c : Card) := cmd 0 ++ codes (ops c)

def verify (c : Card) (u : Data) : Nat → Ops → Label → Bool
  | _,[],s => decide (s=entryState (result c u))
  | i,q::p,s =>
    let b := link q s
    b.ok && !b.pin && sample c u i b.lamp && verify c u (i+1) p b.next

set_option maxHeartbeats 40000000 in
theorem recipes : ∀m t r u, verify ⟨m,t,r⟩ u 1 (ops ⟨m,t,r⟩) (readyState u)=true := by
  decide +kernel

theorem unpackLength (k r : Nat) : (unpack k r).length=k := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => rw [unpack,List.length_cons,ih]

theorem cost (c : Card) : (slot c).length=162 := by
  rw [slot,List.length_append,size,length,ops,unpackLength]

variable {c : Card} {u : Data} {x : Row} {ys : List Nat}
    {s : Label} {p : Ops} {k : Nat}

theorem execute (h : Held x (codes p++ys) 20 (word s)) (v : verify c u k p s=true) :
    Held (stepBy x p.length) ys 20 (entry (result c u)) ∧
    ∀i,i<p.length → Tern.pin (film x) i=false ∧
      sample c u (k+i) (Tern.lamp (film x) i)=true := by
  induction p generalizing x k s with
  | nil =>
    rw [verify,decide_eq_true_eq] at v
    subst s
    rw [List.length_nil,stepBy_zero,← (packet _).1]
    exact ⟨h,fun i hi => False.elim (by omega)⟩
  | cons q p ih =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at v
    rw [codes,List.append_assoc] at h
    obtain ⟨a,b,d⟩ := arc h v.1.1.1
    have z := ih a v.2
    rw [List.length_cons,show p.length+1=1+p.length by omega,stepBy_add]
    refine ⟨z.1,?_⟩
    intro i l
    cases i with
    | zero =>
      rw [Tern.pin,zero,b,Nat.add_zero,← atLamp,zero,d]
      exact ⟨by simpa using v.1.1.2,v.1.2⟩
    | succ i =>
      have w := z.2 i (by omega)
      rw [place,Tern.pin,← compose,← atLamp,← compose,show k+1+i=k+(i+1) by omega] at w
      rw [Tern.pin,← atLamp,show i+1=1+i by omega,show k+(1+i)=k+(i+1) by omega]
      exact w

def Ready (x : Row) (ys : List Nat) (c : Card) (u : Data) :=
  Door x (codes (ops c)++ys) u

theorem enter (h : Held x (slot c++ys) 20 (entry u)) : Ready (film x) ys c u := by
  rw [slot,List.append_assoc,(gates u).1] at h
  exact (openGate (u:=u) h).1

theorem runSlot (a : Ready x ys c u) :
    Held (stepBy (release x) 53) ys 20 (entry (result c u)) ∧
    (∀i,0<i → i<54 → Tern.pin x i=false) ∧
    ∀k,k<9 → Tern.lamp x (6*k+2)=output c u k ∧ Tern.lamp x (6*k+3)=flag c u k := by
  have h := Door.release a
  rw [← (packet u).2] at h
  obtain ⟨b,d⟩ := execute h (recipes c.mode c.toggle c.side u)
  have l : (ops c).length=53 := unpackLength ..
  change Held (stepBy (release x) (ops c).length) ys 20 (entry (result c u)) at b
  change ∀i,i<(ops c).length → _ at d
  rw [l] at b d
  have e (i : Nat) (lo : 0<i) (hi : i<54) :
      Tern.pin x i=false ∧ sample c u i (Tern.lamp x i)=true := by
    have w := d (i-1) (by omega)
    rw [Tern.pin,← atLamp,← place,aligned,show 1+(i-1)=i by omega] at w
    rw [Tern.pin,← atLamp]
    exact w
  refine ⟨b,fun i lo hi => (e i lo hi).1,?_⟩
  intro k r
  have y := (e (6*k+2) (by omega) (by omega)).2
  have z := (e (6*k+3) (by omega) (by omega)).2
  simp [sample,show (6*k+2)/6=k by omega,show (6*k+3)/6=k by omega] at y z
  exact ⟨y,z⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Radix
