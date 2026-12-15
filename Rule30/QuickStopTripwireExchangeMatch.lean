import Rule30.QuickStopTripwireExchangeFacts

/-! Compare two complete receiver histories. No packet appears in
either interior. At every tick they agree at site 28 and therefore
on the whole half-line to its west. -/
namespace Rule30.Quick.Stop.Free.Tripwire.Exchange

def alike (z u : Nat) :=
  decide (∀t : Fin 11,
    let a := Port.forward z t.val
    let b := Port.forward u t.val
    a.testBit 27=b.testBit 27 ∧ ¬Pulse.bitsAt a)

def track : Nat → Nat → Nat → Bool
  | 0,z,u => z.testBit 27 == u.testBit 27
  | i+1,z,u => alike z u && alike (Port.advance z) (Port.advance u) &&
    track i (roll z) (roll u)

private theorem reads {x : Row} {z : Nat} (f : Full x z) :
    Pulse.Packet x ↔ Pulse.bitsAt z := by
  have a : x 28=z.testBit 27 := f 27
  have b : x 29=z.testBit 28 := f 28
  have c : x 30=z.testBit 29 := f 29
  have d : x 31=z.testBit 30 := f 30
  rw [Pulse.Packet,Pulse.bitsAt,a,b,c,d]

variable {x y : Row} {z u t j : Nat}

private theorem front (a : Open x) (b : Open y) (g : Full x z) (q : Full y u)
    (d : alike z u=true) (l : t<11) :
    run x t 28=run y t 28 ∧ ¬Pulse.Packet (run x t) := by
  unfold alike at d
  obtain ⟨p,m⟩ := of_decide_eq_true d ⟨t,l⟩
  have f := a.forward g (t:=t) (by omega)
  have h := b.forward q (t:=t) (by omega)
  exact ⟨(f 27).trans (p.trans (h 27).symm),mt (reads f).mp m⟩

private theorem pair (a : Displays x .one) (g : Full x z) (p : again z=true) :
    Open (run x 11) ∧ Full (run x 11) (Port.advance z) := by
  have e : advance .one (pins x)=.eleven :=
    g.selected.trans (of_decide_eq_true p)
  exact ⟨(a.next (by rw [e];decide)).1,a.1.forward g (t:=11) (by decide)⟩

theorem tracked (a : Displays x .one) (b : Displays y .one)
    (g : Full x z) (q : Full y u) (m : check j z=true) (n : check j u=true)
    (d : track j z u=true) (l : t≤22*j) :
    run x t 28=run y t 28 ∧ (t<22*j → ¬Pulse.Packet (run x t)) := by
  induction j generalizing x y z u t with
  | zero =>
    have h : t=0 := by omega
    rw [track,beq_iff_eq] at d
    subst t
    exact ⟨(g 27).trans (d.trans (q 27).symm),fun v => by omega⟩
  | succ i ih =>
    rw [check,Bool.and_eq_true] at m n
    rw [track,Bool.and_eq_true,Bool.and_eq_true] at d
    by_cases p : t<11
    · have h := front a.1 b.1 g q d.1.1 p
      exact ⟨h.1,fun _ => h.2⟩
    by_cases h : t<22
    · obtain ⟨r,s⟩ := pair a g m.1
      obtain ⟨v,w⟩ := pair b q n.1
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt p)
      have e := front r v s w d.1.2 (t:=k) (by omega)
      rw [run_add,run_add]
      exact ⟨e.1,fun _ => e.2⟩
    obtain ⟨r,s⟩ := a.lap g m.1
    obtain ⟨v,w⟩ := b.lap q n.1
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    have e := ih r v s w m.2 n.2 d.2 (t:=k) (by omega)
    rw [run_add,run_add]
    exact ⟨e.1,fun p => e.2 (by omega)⟩

theorem shared (h : ∀r : Int,r≤28 → x r=y r) (g : ∀i≤t,run x i 28=run y i 28) :
    ∀r : Int,r≤28 → run x t r=run y t r := by
  induction t with
  | zero => exact h
  | succ i ih =>
    intro r l
    by_cases v : r=28
    · subst r;exact g _ (by omega)
    have f := ih (fun j u => g j (by omega))
    simp only [run,step,f (r-1) (by omega),f r l,f (r+1) (by omega)]

set_option maxRecDepth 24000
set_option maxHeartbeats 51000000
set_option Elab.async false

theorem seedTrack : track 7 seed seed=true := by decide +kernel

theorem dataTrack (w : Data) : track 28 (applied w) (applied key)=true := by
  rcases w with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

end Rule30.Quick.Stop.Free.Tripwire.Exchange
