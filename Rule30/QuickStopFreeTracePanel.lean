import Rule30.QuickStopFreeTraceWall

/-! Sites zero, one and two are exactly determined by the time
of the first five-cell hit. No restriction is placed on later
rows of the five input cells. -/
namespace Rule30.Quick.Stop.Free.Trace

abbrev Trio := Bool × Bool × Bool

def trio (x : Row) : Trio := (x 0,x 1,x 2)
def waiting (t : Nat) : Trio :=
  (beat t,(0x578:Nat).testBit (t%11),(0x10f:Nat).testBit (t%11))
def transition (t : Nat) : Trio :=
  ((0x1f0fe9fc3:Nat).testBit t,(0x1e031578:Nat).testBit t,(0x1ebfd110f:Nat).testBit t)
def settled (t : Nat) : Trio :=
  (beat t,(0x78:Nat).testBit (t%11),(0x7af:Nat).testBit (t%11))

variable {x : Row} {t k : Nat}

set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

private theorem table : ∀ b : Bool, ∀ s : Fin (cycles b),
    ∀ j : Fin (layer b s.val).size,
      let v := (layer b s.val).get j.val
      let z := if b then transition s.val else waiting s.val
      3≤(layer b s.val).width ∧
      v.testBit 0=z.1 ∧ v.testBit 1=z.2.1 ∧ v.testBit 2=z.2.2 := by
  decide

theorem span (a : Armed x) (l : t<cycles (hit x)) :
    trio (run x t)=(if hit x then transition t else waiting t) := by
  obtain ⟨j,m⟩ := (round a (Nat.le_of_lt l)).2
  obtain ⟨d,h⟩ := table (hit x) ⟨t,l⟩ j
  change 3≤(layer (hit x) t).width at d
  dsimp only at h
  rw [←m,←Agree.truncate _ _ 0 (by omega),←Agree.truncate _ _ 1 (by omega),
    ←Agree.truncate _ _ 2 (by omega),low_bit _ (by decide),low_bit _ (by decide),
    low_bit _ (by decide)] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

theorem initial (a : Armed x) (e : ∀ j<k,trial x j=false) (l : t<11*k) :
    trio (run x t)=waiting t := by
  have g : hit (run x (11*(t/11)))=false := e _ (by omega)
  have u := span (a.visit (k:=t/11) (fun j w => e _ (by omega))) (t:=t%11)
    (by rw [g];change _<11;omega)
  rw [g,if_neg (by decide),←run_add,show 11*(t/11)+t%11=t by omega] at u
  simpa only [waiting,beat,Nat.mod_mod] using u

theorem middle (a : Armed x) (e : First (trial x) k) (l : t<33) :
    trio (run x (11*k+t))=transition t := by
  have g : hit (run x (11*k))=true := e.1
  rw [run_add,span (a.visit e.2) (by rw [g];exact l),g,if_pos rfl]

theorem after (a : Armed x) (e : First (trial x) k) (l : 11*k+33≤t) :
    trio (run x t)=settled t := by
  have q := (((a.fired e).aligned (t/11-k-3)).loop.2 (t%11) (by omega))
  rw [←run_add,←run_add,show 11*k+33+(11*(t/11-k-3)+t%11)=t by omega] at q
  exact Prod.ext q.1 (Prod.ext (q.2 0 (by decide) (Or.inr (Or.inl (by decide))))
    (q.2 1 (by decide) (Or.inr (Or.inl (by decide)))))

theorem final (a : Armed x) (e : First (trial x) k) (l : 11*k+16≤t) :
    trio (run x t)=settled t := by
  by_cases g : 11*k+33≤t
  · exact after a e g
  have v : ∀ i : Fin 33, 16≤i.val → transition i.val=settled i.val := by
    decide +kernel
  have y := middle a e (t:=t-11*k) (by omega)
  rw [show 11*k+(t-11*k)=t by omega,v ⟨t-11*k,by omega⟩ (by dsimp;omega)] at y
  simpa only [settled,beat,show (t-11*k)%11=t%11 by omega] using y

theorem trace (a : Armed x) (e : First (trial x) k) (t : Nat) :
    trio (run x t)=
      if t<11*k then waiting t
      else if t<11*k+16 then transition (t-11*k)
      else settled t := by
  split
  · exact initial a e.2 (by omega)
  split
  · have y := middle a e (t:=t-11*k) (by omega)
    rw [show 11*k+(t-11*k)=t by omega] at y
    exact y
  exact final a e (by omega)

end Rule30.Quick.Stop.Free.Trace
