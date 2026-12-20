import Rule30.LampStopBorrowToggleContactRun
import Rule30.Locality

/-!
The prefix which starts the stationary controller need not be aligned
to an instruction boundary. For any eventually periodic command stream,
every installation reaching that controller has an eventually periodic west.
-/
namespace Rule30.LampStop.Borrow.Toggle.Contact
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000

variable {x : Row} {g : Write.Script} {b : Bool} {r n p : Nat}

private theorem cycleStock (e : ∀k,n≤k → g (k+p)=g k) (k : Nat) (u : 12*n≤k) :
    stock (Write.deck (Write.compile g)) (k+12*p)=stock (Write.deck (Write.compile g)) k := by
  apply sameStock
  intro i
  rw [Write.deck,Write.deck,show phase (k+12*p+i)=phase (k+i) by
    apply Fin.ext;unfold phase;dsimp;omega]
  have q : (k+12*p+i)/4=(k+i)/4+3*p := by omega
  rw [q,Write.compile,Write.compile,show ((k+i)/4+3*p)%3=(k+i)/4%3 by omega,
    show ((k+i)/4+3*p)/3=(k+i)/4/3+p by omega,e _ (by omega)]

theorem Landed.recurrence (h : Landed x (script g) b r)
    (e : ∀k,n≤k → g (k+p)=g k) (t : Nat) (l : r+97+288*n≤t)
    (i : Int) (w : i≤ -47) : run x (t+288*p) i=run x t i := by
  let k := (t-(r+97))/24
  let u := (t-(r+97))%24
  have a : t=r+97+(24*k+u) := by unfold k u;omega
  have z : 12*n≤k := by unfold k;omega
  have d : u<24 := by unfold u;omega
  rw [show t+288*p=r+97+(24*(k+12*p)+u) by omega,a,run_add,run_add x (r+97),
    run_add,run_add (run x (r+97)) (24*k)]
  apply light_cone
  intro j _ q
  have s : Fits (run x (r+97)) (Write.load (Write.compile g) b) := h.ready
  rw [Write.execute s _ _ (by omega),Write.execute s _ _ (by omega),
    face,face,if_pos (by omega),if_pos (by omega),cycleStock e k z]

theorem Landed.periodic (h : Landed x (script g) b r) (l : 0<p) (e : ∀k,n≤k → g (k+p)=g k) :
    ∃a q : Nat,0<q ∧ a+q≤3^(r+97+288*n+288*p) ∧
      ∀i : Int,i≤ -48-↑a → x (i-↑q)=x i :=
  Periodic.west (by omega : 0<288*p)
    (fun t u i _ v => h.recurrence e t u i (by omega))

def listen : Write.Script := fun _ => .read

theorem retained (b : Bool) (n : Nat) : Write.state listen b n=b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Write.state,ih];rfl

theorem Landed.persistent (h : Landed x (script listen) b r) (t : Nat) :
    Probe.detector.fires (run x t) ↔ b=true ∧ ∃n,t=r+97+288*n+96 := by
  rw [h.infinite]
  simp only [retained,listen,true_and]
  constructor
  · rintro ⟨n,q,s⟩; exact ⟨s,n,q⟩
  rintro ⟨s,n,q⟩;exact ⟨n,q,s⟩

end Rule30.LampStop.Borrow.Toggle.Contact
