import Rule30.DoubleRelayBobbinTrackPostGlintMeetPinSource

/-! At every even tick before the operands meet, the full rows for
the two choices of the eastbound operand differ in exactly its one
current cell. This is a live intervention on the unedited orbit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Meet.Match
open Rotor.Front.Pair.Compass.Queue.Flare
open Quiet.Beam (veto)
open ForwardLoom.Echo (interrupted)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {T p t : Nat}

private theorem switch (a b : Bool) (l : t+3≤T) (e : t%2=0) (i : Nat) :
    (goods T (!a) b t).testBit i=
      if i=2 then !(goods T a b t).testBit i else (goods T a b t).testBit i := by
  have c : car (!a) t=car a t ^^^ 2^2 := by cases a <;> simp [car,e] <;> decide
  unfold goods cargo
  rw [separate _ _ (by omega),separate _ a (by omega),c]
  simp only [Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases z : i=2
  · simp [z]
  simp [z,Ne.symm z]

def left (T p t : Nat) : Int := ↑p-↑T+2+↑t

theorem edit (h : Ready T p) (a b : Bool) (l : t+3≤T) (e : t%2=0) :
    veto (install T p a b) t (left T p t)=run (install T p (!a) b) t := by
  funext j
  rw [veto,left]
  by_cases w : j<↑p-↑T+↑t
  · rw [if_neg (by omega),common h a b (by omega) j w,common h (!a) b (by omega) j w]
  let i := (j-(↑p-↑T+↑t)).toNat
  have f : j=↑p-↑T+↑t+↑i := by unfold i;omega
  rw [f,ray _ _ h.long h.pos,ray _ _ h.long h.pos,switch _ _ l e]
  simp only [show (↑p-↑T+↑t+↑i:Int)=↑p-↑T+2+↑t ↔ i=2 by omega]

theorem movie (h : Ready T p) (a b : Bool) (l : t+3≤T) (e : t%2=0) :
    Pin.Passage.movie (install T p a b) t (left T p t)=
      fun u => run (install T p (!a) b) u 2 := by
  funext u
  rw [Pin.Passage.movie]
  split
  · have g := h.fit.1
    rw [common h a b (by omega) _ (by omega),common h (!a) b (by omega) _ (by omega)]
  rw [edit h a b l e,←run_add,Nat.add_sub_of_le (by omega)]

theorem later (h : Ready T p) (a b : Bool) (l : t+3≤T) (e : t%2=0) (s : Nat) :
    interrupted (veto (install T p a b) t (left T p t)) 1 s ↔ a=true ∧ b=false := by
  rw [edit h a b l e]
  simpa only [ForwardLoom.Echo.interrupted,ForwardLoom.Echo.reading,←run_add,
    Nat.add_assoc,Bool.not_eq_false'] using gate h (!a) b (t+s)

/-- On this one placement there are q independently selectable
in-flight edit dates. For a low right operand this reverses the
entire detector verdict, including the pre-edit history. -/
theorem intervention {w : Word} {r : Nat} {a b : Bool}
    (h : Nineteen.Layout w r a b) {i : Nat} (l : i<2^r) :
    Pin.Passage.Verdict
      (Pin.Passage.movie (row w) (2*i) (206*↑(2^r:Nat)-24+↑(2*i:Nat)))
      (a && !b) (418*2^r-49) := by
  have z : 1≤2^r := Nat.two_pow_pos _
  have v := family _ z
  rw [placed h,show (206*↑(2^r:Nat)-24+↑(2*i:Nat):Int)=
    left (time (2^r)) (center (2^r)) (2*i) by unfold left center time;omega,
    movie v a b (by unfold time;omega) (by omega),
    show 418*2^r-49=time (2^r)+2*center (2^r)-3 by unfold time center;omega,
    show (a && !b)= !(!a || b) by cases a <;> cases b <;> decide]
  exact verdict v (!a) b

/-- After a positive report, every proposed period g > 0 at the
fixed two-site station fails again within an explicit window. -/
theorem window {w : Word} {r s g : Nat} (h : Nineteen.Layout w r false false)
    (hp : 0<g) (hs : 418*2^r-49≤s) :
    ∃ k,2*k≤s-(418*2^r-49)+g+78 ∧
      ForwardLoom.Echo.reading (row w) 1 (s+k) ≠
      ForwardLoom.Echo.reading (row w) 1 (s+k+g) := by
  have z : 1≤2^r := Nat.two_pow_pos _
  have v := family _ z
  have a := port v false false
  have b := Pin.trigger v.fit a (meeting v false false)
  rw [show time (2^r)+2*(↑(center (2^r)):Int).toNat-2=418*2^r-50+2 by
    unfold time center;omega] at b
  obtain ⟨k,l,u⟩ := ForwardLoom.Echo.bound (v.fit.ready a) b
    (by omega : s<s+g) (by omega)
  rw [placed h]
  exact ⟨k,by omega,by rwa [show s+k+g=s+g+k by omega]⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Meet.Match
