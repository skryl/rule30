import Rule30.TagRelayApexReclose

/-! A report is possible precisely on an open return with at least
one high intact. The actual message after total loss contains a two-site
witness to the closed gate at the next genuine attempt. -/
namespace Rule30.TagRelay.Apex.Reclose
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Sustain (Faults arriving)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Siren (encode flag after)
open Rule30.Packet (Has)
set_option maxHeartbeats 6000000

def sample (x : Row) (e : Faults) (n j : Nat) :=
  if j<38 then loop.trial x e (visit*n+16712) (137+↑j) else false
def ticket (q : Nat → Bool) := q 1 && q 5
def main (q : Nat → Bool) := !q 1 && q 5
def marked (q : Nat → Bool) := q 0 && !q 13
def head (q : Nat → Bool) : Word :=
  if !q 0 && q 9 then [] else if ticket q then flag
  else [main q || marked q,false,false,false]
def appendant (q : Nat → Bool) : Word :=
  if ticket q then flag++flag else if marked q then flag
  else if main q then encode [true,false] else []
def waiting (q : Nat → Bool) := !q 0 && q 23
def erased (q : Nat → Bool) := q 1 && !q 25

variable {x : Row} {i : Nibble}

theorem tables (i j : Nibble) (h : i∈Busy.labels) (a : Guardian.Mode) (r : Real i j) :
    let q := Busy.expected (arriving j a)
    head q=Siren.Source.consumed (Busy.refer i) ∧
    appendant q=Siren.Source.emitted (Busy.refer i) ∧
    (waiting q=true ↔ Busy.refer i=Siren.queued) ∧
    (ticket q=true ↔ Busy.refer i=5) ∧
    (erased q=true ↔ j=5 ∧ a=.blank) := by
  cases a <;> decide +revert +kernel

theorem values (g : Prepared x i) (e : Faults) (n : Nat) :
    sample x e n=Busy.expected (arriving (state e i n) (e n)) := by
  have a := loop.message g e n
  funext j
  rw [sample,Busy.expected]
  split
  · have b := a j ‹j<38›
    rw [HiddenTile.Fir.view,Int.zero_add] at b
    exact b.symm
  rfl

theorem read (g : Prepared x i) (h : i∈Busy.seeds) (e : Faults) (n : Nat) :
    head (sample x e n)=(Busy.current i n).tape.take 4 ∧
    (Busy.current i (n+1)).tape=(Busy.current i n).tape.drop 4 ++ appendant (sample x e n) ∧
    (waiting (sample x e n)=true ↔ (Busy.current i n).tape=encode [false] ++ flag) ∧
    (ticket (sample x e n)=true ↔ Busy.requested i n) ∧
    (erased (sample x e n)=true ↔ state e i n=5 ∧ e n=.blank) := by
  have a := Siren.Source.invariant (Busy.selected h) n
  obtain ⟨u,v,p,d,b⟩ := tables _ _ (Busy.stays i (Busy.listed h) n) (e n) (represented h e n)
  rw [values g,u,v,p,d,b,Busy.requested,Busy.current,Busy.current,Busy.translated h,
    Siren.stored a,Siren.flag_iff (Busy.selected h),a.front]
  have q : Siren.Source.current (Busy.refer i) (n+1)=
      after (Siren.Source.current (Busy.refer i) n) 4 := by
    rw [Siren.Source.current,Siren.Source.current,Nat.mul_succ,Rotor.Front.Pair.Compass.Siren.add]
  rw [q,a.pop]
  simp

def report (x : Row) (e : Faults) (dense : Bool) (t : Nat) :=
  Loss.Detect.report 9 dense (loop.trial x e) t

theorem exact_time (g : Prepared x i) (e : Faults) (dense : Bool) (t : Nat) :
    report x e dense t ↔ ∃n,t=visit*n+2104 ∧ state e i n=5 ∧ e n≠.blank :=
  loop.detected g e dense t

theorem forwarded (g : Prepared x i) (e : Faults) (n : Nat) :
    Has (loop.generated x e n) (-877) 4 (if state e i n=5 then 6 else 0) ∧
    Has (loop.trial x e (visit*n+2066)) (-877) 4 (Guardian.packet (state e i n) (e n)) :=
  ⟨loop.emission g e n,loop.received g e n⟩

theorem active (g : Prepared x Busy.start) (e : Faults) (n : Nat) (l : 3≤n) :
    Has (loop.trial x e (visit*n+1683)) (-784) 4 6 ∧
    (loop.trial x e (visit*n+1683) (-785)=true ↔ state e Busy.start n=9) := by
  have b := gate g (by decide) e n
  have p : Busy.requested Busy.start n := by
    apply (Busy.mark (by decide) n).mpr
    by_cases a : n=3
    · exact .inl (a.symm ▸ Busy.missed)
    exact .inr ((Busy.onset n).mpr (by omega))
  unfold Busy.requested at p
  rw [if_pos p] at b
  refine ⟨b.1,?_⟩
  rw [b.2]
  rcases train e n l with a|a <;> rw [a] <;> decide

theorem gate_feedback (g : Prepared x Busy.start) (e : Faults) (n : Nat) (l : 3≤n) :
    loop.trial x e (visit*(n+1)+1683) (-785)=true ↔
      loop.trial x e (visit*n+16712) 138=true ∧ loop.trial x e (visit*n+16712) 162=false := by
  have a := (read g (by decide) e n).2.2.2.2
  rw [(active g e (n+1) (by omega)).2,feedback e n l,←a,erased,
    Bool.and_eq_true,Bool.not_eq_true']
  unfold sample
  rw [if_pos (by decide : 1<38),if_pos (by decide : 25<38),
    show (137:Int)+↑(1:Nat)=138 by decide,show (137:Int)+↑(25:Nat)=162 by decide]

theorem reclosed (g : Prepared x Busy.start) (e : Faults) (n : Nat)
    (l : 3≤n) (a : state e Busy.start n=5) (b : e n=.blank) :
    Has (loop.generated x e n) (-877) 4 6 ∧
    Has (loop.trial x e (visit*n+2066)) (-877) 4 0 ∧
    Has (loop.trial x e (visit*(n+1)+1683)) (-784) 4 6 ∧
    loop.trial x e (visit*(n+1)+1683) (-785)=true ∧
    Has (loop.generated x e (n+1)) (-877) 4 0 ∧
    Has (loop.generated x e (n+2)) (-877) 4 6 := by
  have s := (feedback e n l).mpr ⟨a,b⟩
  have u := opens e (n+1) (by omega) s
  have h := forwarded g e n
  have p := (forwarded g e (n+1)).1
  have q := (forwarded g e (n+2)).1
  rw [a,b] at h
  rw [s] at p
  rw [u] at q
  have r := active g e (n+1) (by omega)
  exact ⟨h.1,h.2,r.1,r.2.mpr s,p,q⟩

theorem controls (g : Prepared x i) (h : i∈Busy.seeds) (b : i≠Busy.start) (e : Faults)
    (dense : Bool) (t : Nat) : ¬report x e dense t := by
  intro s
  obtain ⟨n,_,q,_⟩ := (exact_time g e dense t).mp s
  have r := (wire_labels _ _ (Busy.stays i (Busy.listed h) n) (represented h e n)).2.2 q
  have a := (show ∀j : Nibble,j∈Busy.seeds → j≠Busy.start →
      j∈[Busy.ordinary,Busy.pause,Busy.zero,Busy.empty] by decide +kernel) _ h b
  exact Busy.quiet _ a n r

end Rule30.TagRelay.Apex.Reclose
