import Rule30.TagRelayApexWire

/-! Physical launch and delivery of every promised copy. At the
terminal receiver the report guarantee continues indefinitely.
A missed copy removes one alarm, without changing later deliveries. -/
namespace Rule30.TagRelay.Apex.Pin.Lamp.Wire
open HiddenTile.Fir (view view_run)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Serial (Edits)
open Retry (block miss high)
set_option Elab.async false

variable {i : Nibble} {last n k : Nat} {e : Edits}

theorem region (last : Nat) (i : Nibble) (t : Nat) (j : Int)
    (h : ↑t-↑(Beam.width last)≤j) :
    run (view (seed last i) (-↑(Beam.delay last))) t j=run (Beam.board i) t j := by
  have a := (prepared last i).2.send (Beam.width last+32) 1 t (j-↑(Beam.delay last)) (by omega)
  change run _ (t+Beam.delay last) (j-↑(Beam.delay last)+↑(Beam.delay last))=_ at a
  rw [Nat.add_comm,run_add,(prepared last i).1,Int.sub_add_cancel] at a
  rw [view_run,view,show -↑(Beam.delay last)+j=j-↑(Beam.delay last) by omega]
  exact a.symm

theorem source_alarm (i : Nibble) (dense : Bool) (t : Nat) (l : t≤Live.showAt last) :
    Beacon.Long.test Beacon.Long.count dense (view (seed last i) (-↑(Beam.delay last))) t ↔
      Retry.Live.Halts i ∧ ∃k,t=5542390+2709795*k := by
  rw [←Live.all_ticks (Beam.ready i)]
  have a (j : Nat) (p : j<Beacon.Long.length Beacon.Long.count) :=
    region last i (t+j) sensor (by change j<146969 at p;unfold Beam.width sensor;omega)
  exact ⟨fun u j p v => (a _ p).symm.trans (u _ p v),fun u j p v => (a _ p).trans (u _ p v)⟩

theorem armed (h : Retry.Live.Halts i) : Line.Sender (run (Beam.board i)) true := by
  have s := Beam.normal i
  rw [(Retry.Live.correct i).mpr h] at s
  exact s

theorem reject (h : ¬Retry.Live.Halts i) (last : Nat) (e : Edits) (dense : Bool) (t : Nat) :
    ¬test (received last i e) dense t := by
  have a : Retry.Live.result i=false :=
    Bool.eq_false_iff.mpr (fun q => h ((Retry.Live.correct i).mp q))
  have s := Beam.normal i
  rw [a] at s
  exact (link last i (t+147852)).reject s _ _ _ (by omega)

theorem real_loss (h : Retry.Live.Halts i) (l : n≤last) :
    Live.erasedAt n<Beam.delay last ∧ sent last i (high n)=true ∧
    run (seed last i) (Line.arrival (Beam.delay last) n) 42512=true ∧
    lost last i n 42512=false ∧ ∀j,lost last i n j≠
      run (seed last i) (Line.arrival (Beam.delay last) n) j ↔ j=42512 := by
  have p := Beam.stored _ _ l
  have z := (link last i (Beam.width last)).real (armed h) p.2.1
  refine ⟨Nat.lt_of_le_of_lt p.2.1 p.2.2,?_,z.2⟩
  have v : Live.callAt (high n)=Live.erasedAt n := rfl
  rw [channel _ _ (show Live.callAt (high n)≤Beam.width last from v.symm ▸ p.2.1),
    Line.pin,v,←Line.arrival]
  exact z.2.1

theorem one_loss (h : Retry.Live.Halts i) (last n : Nat) (dense : Bool) (t : Nat) :
    test (received last i (miss n)) dense t ↔
      ∃k,t=Beam.delay last+Live.showAt k ∧ k≠n :=
  (link last i (t+147852)).one_loss (armed h) _ _ _ (by omega)

theorem recovered (h : Retry.Live.Halts i) (last n : Nat) (dense : Bool) (t : Nat) :
    Beacon.Long.test Beacon.Long.count dense (lost last i n) t ↔
      ∃k,t=3897750+2709795*k :=
  (link last i (Live.erasedAt n+t+147852)).recovered (armed h) _ _ _ (Nat.le_refl _)

/-- No finite horizon remains in this equivalence. Every late
complete packet produces a match on the same physical column. -/
theorem recurring (last : Nat) (i : Nibble) (l : Retry.Erasures e) (h : e 0=none)
    (p : ∀j,∃k,j≤k ∧ e (5*k+6)=none ∧ e (5*k+7)=none) (dense : Bool) :
    (∀u,∃t,u≤t ∧ test (received last i e) dense t) ↔ Retry.Live.Halts i := by
  constructor
  · intro a
    obtain ⟨t,_,v⟩ := a 0
    exact ((accepts last i l _ _).mp v).1
  intro a u
  obtain ⟨j,q,w⟩ := p u
  exact ⟨Beam.delay last+Live.showAt j,by rw [Live.formula];omega,
    (accepts last i l _ _).mpr ⟨a,h,j,rfl,w⟩⟩

theorem subsequent (h : Retry.Live.Halts i) (last : Nat) (a : n<k) :
    let after := fun j => run (lost last i n) (Live.callAt j-Live.erasedAt n) 42512
    block after (k+1)=Retry.flag := by
  have s := armed h
  have v : Retry.fired true (miss n)=true := by rw [Retry.fired,Live.miss_opening];rfl
  have f := train s.prepared (miss n) k
  rw [if_pos v] at f
  have z (j : Nat) (u : 5*k+5≤j) :
      run (lost last i n) (Live.callAt j-Live.erasedAt n) 42512=
        Retry.sent (run (Beam.board i) 662650) (miss n) j := by
    have g := link last i (Live.callAt j+Live.erasedAt n)
    have m := g.delivered (miss n) j (by omega)
    rw [Line.pin,show Beam.delay last+Live.callAt j=
      Line.arrival (Beam.delay last) n+(Live.callAt j-Live.erasedAt n) by
        unfold Line.arrival Live.callAt Live.erasedAt Retry.high Retry.tick;omega,
      g.after s (n:=n) (by omega),Retry.delivered,show miss n j=none from
        if_neg (by unfold Retry.high;omega),Serial.untouched] at m
    exact m
  dsimp only
  rw [Retry.block,z _ (by omega),z _ (by omega),z _ (by omega),z _ (by omega)]
  exact f

theorem already_sent (h : Retry.Live.Halts i) (a : n<k) (l : k≤last) :
    let after := fun j => run (lost last i n) (Live.callAt j-Live.erasedAt n) 42512
    Live.callAt (5*k+8)<Beam.delay last ∧
    block (sent last i) (k+1)=Retry.flag ∧ block after (k+1)=Retry.flag := by
  have p := payload i l
  rw [if_pos ((Retry.Live.correct i).mpr h)] at p
  exact ⟨p.1,p.2.2,subsequent h last a⟩

end Rule30.TagRelay.Apex.Pin.Lamp.Wire
