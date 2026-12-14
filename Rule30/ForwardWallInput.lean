import Rule30.ForwardWallGrowth

/-!
A finite initial bank, with one independent state per 200 rays and a
single end bit. The empty bank is exactly the seed consisting of one 1.
-/
namespace Rule30.ForwardWall
open RingScan

def packet (s : State) (i : Nat) :=
  if i<180 then false else
    match i-180 with
    | 0 => true
    | 3 => !s.mode
    | 5 => s.mode
    | 6 => s.hand
    | 7 => s.p.y
    | 8 => s.p.z
    | 9 => s.p.u
    | 10 => s.p.v
    | _ => false

def setup (count : Nat) (p : Nat → State) (i : Nat) :=
  if i=200*count then true
  else if i<200*count then packet (p (i/200)) (i%200) else false

def installed (i : Nat) : Slot := ⟨200*i+181,0⟩

variable (count : Nat) (p : Nat → State) {i j n : Nat}

theorem respects (q : Nat → State) (e : ∀ i<count,p i=q i) :
    setup count p=setup count q := by
  funext k
  unfold setup
  split
  · rfl
  split
  · rw [e _ (by omega)]
  rfl

theorem limit : Edge (setup count p) (200*count) := by
  constructor
  · simp [setup]
  intro j h
  rw [setup,if_neg (by omega),if_neg (by omega)]

theorem empty (k : Nat) : setup 0 p k=decide (k=0) := by simp [setup]

theorem input (h : i<count) (k : Nat) (l : k<200) :
    setup count p (200*i+k)=packet (p i) k := by
  rw [setup,if_neg (by omega),if_pos (by omega),show (200*i+k)/200=i by omega,
    show (200*i+k)%200=k by omega]

theorem shielded (h : i<count) : Isolated (setup count p) (200*i+180) := by
  refine ⟨by omega,?_,?_⟩
  · rw [input count p h _ (by decide)]
    rfl
  intro j s t
  rw [show j=200*i+(j-200*i) by omega,input count p h _ (by omega),packet,if_pos (by omega)]

theorem driven (h : i<count) : Drive (setup count p) (installed i).base 80 := by
  change Drive _ (200*i+181) _
  apply (shielded count p h).wall (by omega)
  · rw [input count p h 181 (by decide),show 200*i+181+1=200*i+182 by omega,
      input count p h 182 (by decide)]
    rfl
  intro k u v
  omega

theorem loaded (h : i<count) : strip (setup count p) (installed i).base=(p i).word := by
  simp only [strip,installed,Nat.add_assoc]
  rw [input count p h _ (by decide),input count p h _ (by decide),input count p h _ (by decide),
    input count p h _ (by decide),input count p h _ (by decide),input count p h _ (by decide),
    input count p h _ (by decide),input count p h _ (by decide),input count p h _ (by decide)]
  rfl

theorem present (h : i<count) :
    Active (setup count p) (200*count) n (installed i) := by
  apply Active.later (n := 0) _ (Nat.zero_le n)
  constructor
  · change 200*i+181≤200*count+1
    omega
  refine ⟨by change 0<8;decide,driven count p h,?_⟩
  change (strip (setup count p) (installed i).base).h.ready
  rw [loaded count p h]
  exact ⟨rfl,rfl,rfl⟩

theorem program (h : i<count) (n : Nat) :
    memory (setup count p) (200*count) n (installed i)=(p i).advance n := by
  have e : memory (setup count p) (200*count) 0 (installed i)=p i := by
    change (strip (setup count p) (installed i).base).state=_
    rw [loaded count p h,State.decode]
  have u := (present count p (n:=0) h).future n
  rw [Nat.zero_add,e] at u
  exact u

theorem separated (h : i<j) : (installed i).base+198<(installed j).base := by
  simp only [installed]
  omega

end Rule30.ForwardWall
