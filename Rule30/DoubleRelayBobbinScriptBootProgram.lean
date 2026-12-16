import Rule30.DoubleRelayBobbinScriptBootDigits

/-! A fixed script loader and the original interpreter. Twenty-one additional label states handle two binary fields, a unary entry label and the skips on every subsequent rewind. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Boot

set_option Elab.async false

inductive Label where
  | test (d : Bool)
  | digit (d : Bool)
  | shift (d : Bool)
  | push (d : Bool)
  | extra (d : Bool)
  | drain (d : Bool)
  | add (d : Bool)
  | address | build
  | skip (d : Bool)
  | discard (d : Bool)
  | ignore
  | run (q : PC)
  deriving DecidableEq, Repr

def axis (d : Bool) : Axis := if d then .Y else .X
def next (d : Bool) : Label := if d then .address else .test true
def pass (d : Bool) : Label := if d then .ignore else .skip true

def lift : Instr PC → Instr Label
  | .read y n => .read (.run y) (.run n)
  | .inc a q => .inc a (.run q)
  | .dec a q r => .dec a (.run q) (.run r)
  | .rewind _ => .rewind (.skip false)
  | .halt => .halt

/-- Each bit adds zero or one to Z, then each selected register
token contributes two more units to Z. Finally Z is drained back
into the selected register, leaving the other register unchanged. -/
def program : Program Label
  | .test d => .read (.digit d) (next d)
  | .digit d => .read (.extra d) (.shift d)
  | .shift d => .dec (axis d) (.push d) (.drain d)
  | .push d => .inc .Z (.extra d)
  | .extra d => .inc .Z (.shift d)
  | .drain d => .dec .Z (.add d) (.test d)
  | .add d => .inc (axis d) (.drain d)
  | .address => .read (.run .seek) .build
  | .build => .inc .Z .address
  | .skip d => .read (.discard d) (pass d)
  | .discard d => .read (.skip d) (.skip d)
  | .ignore => .read (.run .seek) .ignore
  | .run q => lift (Script.program q)

def embed (s : Config PC) : Config Label := ⟨.run s.pc,s.x,s.y,s.z,s.tape⟩

def start (t : Tape) : Config Label := ⟨.test false,0,0,0,t⟩

def Travel (bs : Tape) (s v : Config Label) :=
  ∃ k, 0<k ∧ iterateSource (step program bs) s k=v

theorem append (bs : Tape) (s : Config Label) (k j : Nat) :
    iterateSource (step program bs) s (k+j) =
      iterateSource (step program bs) (iterateSource (step program bs) s k) j := by
  induction k generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ k ih => rw [Nat.succ_add,iterateSource,iterateSource,ih]

theorem Travel.trans {bs : Tape} {s v t : Config Label}
    (a : Travel bs s v) (b : Travel bs v t) : Travel bs s t := by
  obtain ⟨i,l,h⟩ := a
  obtain ⟨j,r,g⟩ := b
  exact ⟨i+j,by omega,by rw [append,h,g]⟩

theorem stable (bs : Tape) {v : Config Label} (h : stopped program v) (n : Nat) :
    iterateSource (step program bs) v n=v := by
  unfold stopped at h
  induction n with
  | zero => rfl
  | succ n ih => rwa [iterateSource,step,h]

theorem Travel.halts {bs : Tape} {s v : Config Label} (h : Travel bs s v) :
    Halts (step program bs) (stopped program) s ↔
      Halts (step program bs) (stopped program) v := by
  obtain ⟨k,_,u⟩ := h
  constructor
  · rintro ⟨n,a⟩
    refine ⟨n,?_⟩
    rw [←u,←append,Nat.add_comm,append,stable bs a]
    exact a
  rintro ⟨n,a⟩
  exact ⟨k+n,by rw [append,u];exact a⟩

end Rule30.DoubleRelay.Bobbin.Script.Boot
