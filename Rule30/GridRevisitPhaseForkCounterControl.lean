import Rule30.GridRevisitPhaseForkCounterOrbit

/-!
The intervention here diagnoses causation. The unedited computer
requires no intervention. Replacing one generated raw tap at any
instruction changes which input region supplies the 34-tick charge.
The rest of the instruction and the incoming count stay fixed.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Counter
open HiddenFollow HiddenFollow.Phase HiddenTile
open Pair (Bits)
open Ruler (frame)
open Relay (put)
open Fetch (Idle Signal)

def Rest (x : Row) (j : Int) (p : Nat) (a : Cmd) :=
  Xor.Cell x (j-5511) p true ∧
  Fetch.Chain x (j-11022) (p+85) [a.op] ∧
  Xor.Cell x (j-24442) (p+98) false ∧
  Fetch.Stock x (j-29953) (p+183) Xor.pad

def Live (x : Row) (j : Int) (a : Cmd) (d : Bool) :=
  Tap.Core x (j-1194) d ∧ Tail x (j-1194) 531 a.positive ∧ Rest x j 603 a

variable {x y : Row} {j : Int} {a : Cmd} {d : Bool} {p q t n : Nat}

theorem Rest.wait (h : Rest x j p a) (g : Idle x (j-5511) p t) :
    Rest (frame x t) j (p+t) a ∧ Idle x (j-30691) (p+255) t := by
  obtain ⟨b,c,e,f⟩ := h
  obtain ⟨b',r⟩ := b.wait g
  rw [show j-5511-5511=j-11022 by omega] at r
  have c' := c.wait r
  obtain ⟨_,s⟩ := Fetch.Stock.after (e:=a.op) c.2.1 (Fetch.previous c.1 r)
  rw [show a.op.size=12226 by rfl,show j-11022-1194-↑(12226:Nat)=j-24442 by omega,
    show p+85+13=p+98 by omega] at s
  obtain ⟨e',u⟩ := e.wait s
  rw [show j-24442-5511=j-29953 by omega,show p+98+85=p+183 by omega] at u
  obtain ⟨f',v⟩ := f.wait u
  rw [show width Xor.pad=738 by rfl,show j-29953-↑(738:Nat)=j-30691 by omega,
    show shift Xor.pad=72 by rfl,show p+183+72=p+255 by omega] at v
  rw [show p+85+t=p+t+85 by omega] at c'
  rw [show p+98+t=p+t+98 by omega] at e'
  rw [show p+183+t=p+t+183 by omega] at f'
  exact ⟨⟨b',c',e',f'⟩,v⟩

theorem Rest.rephase (h : Rest x j p a) (l : p%34=q%34) : Rest x j q a := by
  obtain ⟨b,c,e,f⟩ := h
  exact ⟨⟨b.1.rephase l,b.2.rephase (by omega)⟩,c.rephase (by omega),
    ⟨e.1.rephase (by omega),e.2.rephase (by omega)⟩,f.rephase (by omega)⟩

theorem Rest.congr (h : Rest x j p a) (l : ∀ i<j-5511,x i=y i) : Rest y j p a := by
  obtain ⟨b,c,e,f⟩ := h
  exact ⟨⟨b.1.congr l,b.2.congr (fun i m => l _ (by omega))⟩,
    c.congr (fun i m => l _ (by omega)),⟨e.1.congr (fun i m => l _ (by omega)),
    e.2.congr (fun i m => l _ (by omega))⟩,f.congr (fun i m => l _ (by omega))⟩

theorem Block.idle (h : Block x j a) (g : Idle x j 24 t) :
    Idle x (j-30691) 24 t := by
  have v := (h.1.2.wait (Fetch.previous h.1.1 g)).2
  rw [show j-1194-4317=j-5511 by omega] at v
  have r : Rest x j 109 a := h.2
  exact (r.wait v).2.rephase (by decide)

theorem Block.live (h : Block x j a) (g : At x j t n) :
    Live (frame x (t+34*n+500)) j a (decide (n=0)) := by
  have s : Signal x j 24 (t+34*n) (decide (n=0)) := g
  obtain ⟨e,w⟩ := Fetch.sample s h.1.1
  obtain ⟨u,v⟩ := h.1.2.wait (t:=t+34*n+500) (fun i l => w.1 i (by omega))
  rw [show j-1194-4317=j-5511 by omega] at v
  have r : Rest x j 109 a := h.2
  exact ⟨e,u.rephase s.phase,(r.wait v).1.rephase (by have := s.phase;omega)⟩

theorem Live.write (h : Live x j a d) (b : Bool) : Live (put x (j-675) b) j a b := by
  have u := h.1.write b
  rw [show j-1194+519=j-675 by omega] at u
  refine ⟨u,h.2.1.congr ?_,h.2.2.congr ?_⟩ <;> intro i l <;> rw [put,if_neg (by omega)]

theorem Live.send (h : Live x j a d) :
    Signal x (j-30691) 858 (22450+34*(if d then a.zero else a.positive).toNat)
      (d && !a.zero) := by
  obtain ⟨g,w,b,c,e,f⟩ := h
  have r := w.send g
  rw [show j-1194-4317=j-5511 by omega] at r
  have z := b.pass r
  rw [show j-5511-5511=j-11022 by omega] at z
  have u := c.step z
  rw [(a.right d).1,(a.right d).2,show a.op.finish (j-11022)=j-24442 by
    unfold Fetch.Job.finish;rw [show a.op.size=12226 by rfl];omega] at u
  have v := e.pass u
  rw [show j-24442-5511=j-29953 by omega,Bool.xor_false] at v
  have k := pad_pass f v
  rw [show j-29953-738=j-30691 by omega,
    show period a.positive d-500+Xor.period d+(10051+34*d.toNat)+
      Xor.period (d && !a.zero)+540=22450+34*(if d then a.zero else a.positive).toNat by
      cases a with
      | mk az ap => cases az <;> cases ap <;> cases d <;> decide] at k
  exact k

theorem causal {f : Bits} {k : Nat} (v : Program) (h : Delay.Latch.First f k)
    (m : Nat) (b : Bool) :
    let z := machine f v
    let j := ray m
    let x' := put (frame z (time m+34*count k v m+500)) (j-675) b
    Signal x' (ray (m+1)) 858 (22450+34*(if b then z (j-18833) else z (j-4058)).toNat)
      (b && !z (j-18833)) := by
  dsimp only
  rw [show ray (m+1)=ray m-30691 by unfold ray;omega,
    (field f v m).pins.1,(field f v m).pins.2]
  exact (((field f v m).block.live (reaches v h m)).write b).send

theorem absent {f : Bits} (v : Program) (h : ∀i,f i=false) (m t : Nat) :
    Border (frame (machine f v) t) (ray m) (24+t) := by
  have g (n : Nat) : Idle (machine f v) (ray n) 24 (t+1) := by
    induction n with
    | zero => exact fun i _ => Fork.absent _ _ _ h _
    | succ n ih =>
      rw [show ray (n+1)=ray n-30691 by unfold ray;omega]
      exact (field f v n).block.idle ih
  exact g m t (by omega)

end Rule30.Grid.Revisit.PhaseCounter.Fork.Counter
