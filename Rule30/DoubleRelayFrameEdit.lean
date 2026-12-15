import Rule30.DoubleRelayFrameLoop

/-!
After a PC edit every subsequent frame opens with all lower
cells unchanged and the current low bit complemented. The
stationary detector reverses its verdict, with all earlier
column samples retained.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Frame
open Wire (At Tape site flow)
open Fixed (Bits)
open Blocks (clean)

def Different (x y : Row) (s : Int) :=
  y s=(!x s) ∧ read x s=read y s ∧ ∀ j<s,x j=y j

theorem opposite (r : Role) (q : Bool) :
    flow (clean r.token.role) (!q)=(!flow (clean r.token.role) q) := by
  cases r with
  | debit b | credit b | bias b => cases b <;> cases q <;> rfl
  | last | judge => cases q <;> rfl

variable {m u : Nat} {x y : Row} {q b r : Bool} {bs : Bits} {ds : Tape} {p : List Role}

theorem agreement (h : At m x ds q) (g : At m y ds (!q)) : Different x y (site m ds.length) := by
  have a (j : Int) (l : j<site m ds.length) : x j=y j := by
    have e := (h.live.base (j-site m ds.length) (by omega)).trans
      (g.live.base (j-site m ds.length) (by omega)).symm
    simpa only [Wire.view,Wire.localRow,Int.sub_add_cancel] using e
  refine ⟨by rw [h.bit,g.bit],?_,a⟩
  rw [read,read,a _ (by omega),a _ (by omega),a _ (by omega)]

theorem subsequent (h : At m x (deck p) q) (g : At m y (deck p) (!q)) (i : Nat) (l : i≤p.length) :
    Different (run x (143*i)) (run y (143*i)) (site m (deck p).length-99*↑i) := by
  induction p generalizing x y i q with
  | nil =>
    have z : i=0 := by simpa using l
    subst i
    simpa [run] using agreement h g
  | cons r p ih =>
    cases i with
    | zero => simpa [run] using agreement h g
    | succ i =>
      have e := next g
      rw [opposite] at e
      rw [Nat.mul_succ,Nat.add_comm,run_add,run_add,
        show site m (deck (r::p)).length-99*↑(i+1:Nat)=
          site m (deck (r::p)).length-99-99*↑i by omega,drift]
      exact ih (next h) e i (by simpa using l)

theorem afterEdit (h : At m x (body b bs) q) (i : Nat) (l : i≤(suffix bs).length) :
    let s := head m bs
    Different (run x (143+143*i)) (run (cut s x) (15+143*i)) (s-99-99*↑i) := by
  have a := subsequent (pass h).copy (forced h).copy i l
  rw [←run_add,←run_add,←run_add,←run_add,(position m b bs).2.2.2] at a
  simp only [←Nat.add_assoc] at a
  exact a

theorem history (e : bs=[] ∨ Peak bs) (h : At m x ds q)
    (v : At m (run x u) (body b bs) r) :
    Window.History x (u+128) (head m bs-88) (!flow ds q) (Wire.time m ds.length) := by
  have a := armed v
  rw [←run_add] at a
  obtain ⟨l,p⟩ := synchronized h a
  rw [trigger,List.length_cons] at l
  have z := (position m b bs).2.1
  apply Window.splice h.report (by unfold Wire.time;omega)
    (by unfold head Wire.site Window.center;have := Window.pinLarge (Wire.horizon m);omega)
  have f := a.forcedReport
  have d (k : Bool) : flow (opening bs) k=mix (tm (value bs)) k := by
    rw [opening,Wire.flow,Wire.copy,result e]
  rw [command,d,complement] at f
  rw [show Wire.time m ds.length-(u+128)=
      2+13*(opening bs).length+Window.lag (Wire.horizon m) by unfold Wire.time;omega,
    ←p,trigger,Wire.flow,command,d]
  rw [Wire.changed,←run_add,←trigger,z,show head m bs-81-7=head m bs-88 by omega,
    show u+117+11=u+128 by omega] at f
  exact f

def stamp (pre : Bits) (b : Bool) (bs : Bits) := elapsed pre (b::bs)+delay bs.length

theorem intervention (pre : Bits) (b q : Bool) (e : bs=[] ∨ Peak bs) :
    let m := width (pre++b::bs).length
    let x := data (pre++b::bs) q
    let u := stamp pre b bs
    let y := run x u
    let s := head m bs
    let r := mix b (mix (tm (value pre)) q)
    let z := cut s y
    run x (u+128) (s-88)=r ∧
      Branch m (run x (u+130)) bs r ∧ Branch m (run z 2) bs (!r) ∧
      (∀ i≤(suffix bs).length,
        Different (run y (143+143*i)) (run z (15+143*i)) (s-99-99*↑i)) ∧
      Window.History x (u+128) (s-88) (!tm (value (q::(pre++b::bs)))) (time (pre++b::bs).length) := by
  have h := supply (pre++b::bs) q
  have a := debitRun (walk pre h)
  rw [←run_add,←stamp] at a
  have g := history e h a
  have p := (pass a).copy
  rw [←run_add,←run_add] at p
  have t := (synchronized h p).2
  have a0 : mix (tm (value bs)) (mix b (mix (tm (value pre)) q))=
      tm (value (q::(pre++b::bs))) := by
    rw [Fixed.addBit q,Fixed.joinBits,Fixed.addBit b]
    cases tm (value bs) <;> cases tm (value pre) <;> cases b <;> cases q <;> rfl
  rw [result e,a0] at t
  have v := switch e a
  dsimp only
  rw [run_add,run_add]
  refine ⟨v.1,v.2.2.1,v.2.2.2.1,afterEdit a,?_⟩
  rw [←t,exactSize] at g
  exact g

end Rule30.Two.Feedback.Five.Watch.Fold.Frame
