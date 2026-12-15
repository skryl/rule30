import Rule30.WatchHeadCanalMeterLock

/-! A standard packet at the eastern station supplies the low
write operand after four more ordinary writes. The first read
of that operand precedes the local Canal pair by twelve ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter
open Packet

private def atTime : Stage → List Stage → Nat → Stage
  | d,_,0 => d
  | _,[],_+1 => start
  | _,e::es,i+1 => atTime e es i

variable {x : Row} {i t : Nat}

private theorem seen {d : Stage} {ds : List Stage} (a : Lower x 0 t)
    (h : d.holds x 0) (v : check t d ds=true) (l : i≤ds.length) :
    (atTime d ds i).holds (run x i) 0 := by
  induction i generalizing x d ds t with
  | zero => rw [atTime];exact h
  | succ i ih =>
    cases ds with
    | nil => simp at l
    | cons e es =>
      rw [check,Bool.and_eq_true] at v
      obtain ⟨_,m,q⟩ := Stage.advance a h v.1
      rw [atTime,show i+1=1+i by omega,run_add]
      exact ih m q v.2 (by simp at l;exact l)

private theorem values : ∀i : Fin 5,
    let d := atTime start crossing (13+26*i.val)
    11≤d.width ∧ ∀v∈d.free,d.val v%2^11=if i.val=4 then 0x523 else 0x1b3 := by
  decide +kernel

theorem taps (a : Pulse x 41) (l : i≤4) :
    Has (run x (13+26*i)) 1 11 (if i=4 then 0x523 else 0x1b3) := by
  have p : start.holds x 0 := a.ready
  obtain ⟨v,e,r⟩ := seen (t:=12) a.1.west p crossed (i:=13+26*i) (by rw [width];omega)
  obtain ⟨m,f⟩ := values ⟨i,by omega⟩
  have q : (atTime start crossing (13+26*i)).val v%2^11=
      if i=4 then 0x523 else 0x1b3 := f v e
  change 11≤(atTime start crossing (13+26*i)).width at m
  intro j k
  rw [←q,Nat.testBit_mod_two_pow,decide_eq_true k,Bool.true_and]
  exact r _ (by omega)

theorem contact (a : Pulse x 41) : Arrival (run x 117) := by
  have b := (a.transfer.1.1 117 (by decide)).1
  exact ⟨b.phase (by decide),taps a (i:=4) (by decide)⟩

theorem passing (a : Pulse x 41) (l : i<117) (p : i%26=13) :
    Ready (run x i) true := by
  obtain ⟨k,d⟩ : ∃k : Nat,i=13+26*k := ⟨i/26,by omega⟩
  have h := (a.transfer.1.1 i (by omega)).1
  refine ⟨h.phase (by omega),?_⟩
  have q := taps a (i:=k) (by omega)
  rw [←d,if_neg (by omega)] at q
  intro j v
  rw [←q j (by omega),show frame true=0x1b3%2^7 by decide,
    Nat.testBit_mod_two_pow,decide_eq_true v,Bool.true_and]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter
