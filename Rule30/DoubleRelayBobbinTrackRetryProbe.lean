import Rule30.DoubleRelayBobbinTrackRetryMark

/-! At any authenticated opening one sample recognizes each of the
three possible head symbols. Test a fixed word of length r, including
its end, with r+1 raw samples. The coordinates come from the proposed
word, the address and the common panel. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

variable (q : Queue.Panel) (j : Nat)

def lowDelay := 2^j*(if reference q j then 7 else 1)

theorem low (w : Word) :
    q.after (q.deck j w) (lowDelay q j) (q.tap (j+2))=true ↔ w.head?=some false := by
  rw [Queue.Panel.deck,q.clock,Queue.formula,lowDelay,←Nat.mul_add]
  cases w with
  | nil =>
    rw [Queue.body]
    have z := half q j 0
    cases e : reference q j
    · rw [e] at z
      rw [show 0+1+(if false=true then 7 else 1)=2+4*0 by decide,z];simp
    rw [show 0+1+(if true=true then 7 else 1)=4*2 by decide,zero];simp
  | cons b w =>
    rw [Queue.body]
    let n := Queue.body w
    cases b <;> cases e : reference q j
    · rw [show 4+2*false.toNat+8*n+1+(if false=true then 7 else 1)=2+4*(1+2*n) by
        simp;omega,half,e,decide_eq_true (by omega : (1+2*n)%2=1)];simp
    · rw [show 4+2*false.toNat+8*n+1+(if true=true then 7 else 1)=4*(3+2*n) by
        simp;omega,zero,decide_eq_true (by omega : (3+2*n)%2=1)];simp
    · rw [show 4+2*true.toNat+8*n+1+(if false=true then 7 else 1)=4*(2+2*n) by
        simp;omega,zero,decide_eq_false (by omega : ¬(2+2*n)%2=1)];simp
    · rw [show 4+2*true.toNat+8*n+1+(if true=true then 7 else 1)=2+4*(3+2*n) by
        simp;omega,half,e,decide_eq_true (by omega : (3+2*n)%2=1)];simp

structure Probe where
  date : Nat
  ray : Int
  level : Bool

def Probe.later (t : Nat) (v : Probe) : Probe := {v with date:=t+v.date}

def inspect (x : Row) (v : List Probe) :=
  v.all (fun z => Ruler.frame x z.date z.ray == z.level)

theorem later (x : Row) (t : Nat) (v : List Probe) :
    inspect x (v.map (Probe.later t))=inspect (Ruler.frame x t) v := by
  simp only [inspect,List.all_map,Function.comp_def,Probe.later,Ruler.add]

def probe : Option Bool → Probe
  | none => ⟨q.P*delay q j,q.tap (j+2),true⟩
  | some false => ⟨q.P*lowDelay q j,q.tap (j+2),true⟩
  | some true => ⟨q.P*2^j,q.tap (j+1),false⟩

theorem probe_head (w : Word) (b : Option Bool) :
    Ruler.frame (q.deck j w) (probe q j b).date (probe q j b).ray=(probe q j b).level ↔
      w.head?=b := by
  match b with
  | none => exact (sample q j w).trans (by cases w <;> simp)
  | some false => exact low q j w
  | some true => exact Contact.ray q j w

def probes (q : Queue.Panel) (j : Nat) : Word → List Probe
  | [] => [probe q j none]
  | b::u => probe q j (some b) ::
      (probes q (j+3) u).map (Probe.later (q.P*Queue.skip j b))

theorem count (u : Word) : (probes q j u).length=u.length+1 := by
  induction u generalizing j with
  | nil => rfl
  | cons b u ih => rw [probes,List.length_cons,List.length_cons,List.length_map,ih]

theorem inspect_cons (x : Row) (z : Probe) (v : List Probe) :
    inspect x (z::v)=true ↔ Ruler.frame x z.date z.ray=z.level ∧ inspect x v=true := by
  simp [inspect]

theorem exact_word (u w : Word) :
    inspect (q.deck j w) (probes q j u)=true ↔ w=u := by
  induction u generalizing j w with
  | nil =>
    rw [probes,inspect_cons,probe_head]
    cases w <;> simp [inspect]
  | cons b u ih =>
    rw [probes,inspect_cons,probe_head,later]
    cases w with
    | nil => simp
    | cons a w =>
      by_cases h : a=b
      · subst a
        rw [show Ruler.frame (q.deck j (b::w)) (q.P*Queue.skip j b)=q.deck (j+3) w from
          q.advance ..,ih]
        simp
      simp [h]

theorem opening {p : CTS.Program} {w : Word} {n t : Nat}
    (o : Contact.Open p.size (Queue.data p).length ((Queue.code p).row w) n t)
    (u : Word) :
    inspect ((Queue.code p).row w) ((probes (Queue.panel p) (3*n) u).map (Probe.later t))=true ↔
      (iterateSource CTS.next (CTS.initial p w) n).tape=u := by
  rw [later,o.arrival]
  exact exact_word ..

end Rule30.DoubleRelay.Bobbin.Track.Retry
