import Rule30.WatchHeadCanalParity

/-! No earlier marked one occurs. The first generation writes a
string of zeros followed by one. Only the final command of the
second generation appends, on both branches. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Parity
open Compass.Pulse (Word)

def middle (w : Word) := List.replicate (zeros w) false++[true]

private theorem rep (a b : Nat) : List.replicate (a+b) false=
    List.replicate a false++List.replicate b false := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ (n:=a),List.cons_append]

theorem generation (w v : Word) :
    Span (initial (tape w++v)) (tape w).length (initial (v++middle w)) (writes w) := by
  induction w generalizing v with
  | nil => exact block false true v
  | cons a w ih =>
    let r := tape w++v
    have p := block a false (group true false++r)
    have q := block true false (r++out a false)
    rw [List.append_assoc] at p
    have x := join p q
    have b := ih (v++out a false++out true false)
    have e : initial (r++out a false++out true false)=
        initial (tape w++(v++out a false++out true false)) := by
      simp [r,List.append_assoc]
    rw [e] at x
    have d := join x b
    have o : out a false++out true false=List.replicate (4+2*a.toNat) false := by
      cases a <;> rfl
    have z : v++out a false++out true false++middle w=v++middle (a::w) := by
      rw [List.append_assoc v, o,middle,middle,zeros,rep (4+2*a.toNat) (zeros w)]
      simp only [List.append_assoc]
    rw [z,show 1+a.toNat+false.toNat+(1+true.toNat+false.toNat)+writes w=writes (a::w)
      by rw [writes];simp;omega] at d
    rw [show (tape (a::w)).length=4+4+(tape w).length by rw [width,width,List.length_cons];omega,
      tape,List.append_assoc,List.append_assoc]
    exact d

theorem generated (w : Word) :
    Span (initial (tape w)) (tape w).length (initial (middle w)) (writes w) := by
  simpa only [List.append_nil,List.nil_append] using generation w []

theorem count (w : Word) : Scan.count prog (tape w)=(tape w).length+(zeros w+1) := by
  have a := congrArg CTS.Config.tape (Scan.finish prog (tape w))
  rw [Scan.result] at a
  have q := congrArg CTS.Config.tape (generated w).1
  have e : Scan.emitted prog 0 (tape w)=middle w := a.symm.trans q
  rw [Scan.count,Scan.size,e,middle,List.length_append,List.length_replicate]
  rfl

theorem turn (k : Nat) (w : Word) : CTS.next (config k (false::w))=config (k+1) w := by
  have e : (k%4+1)%4=(k+1)%4 := by omega
  simp [CTS.next,config,e,prog]

theorem drop (k r : Nat) :
    Span (config k (List.replicate r false++[true])) r (config (k+r) [true]) 0 := by
  induction r generalizing k with
  | zero => exact ⟨rfl,fun i h => by omega,rfl⟩
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append,show r+1=1+r by omega,
      show k+(1+r)=k+1+r by omega]
    apply join (u:=0) (v:=0) _ (ih (k+1))
    refine ⟨turn ..,?_,?_⟩
    · intro i h
      rw [show i=0 by omega,iterateSource]
      exact fun e => Bool.false_ne_true (Option.some.inj e.2)
    simp [tally,config]

def last (w : Word) := config (zeros w) [true]
def stop (a : Bool) := if a then config 0 [true] else config 2 [false]

theorem atLast (w : Word) :
    Span (initial (tape w)) ((tape w).length+zeros w) (last w) (writes w) := by
  have h := drop 0 (zeros w)
  rw [Nat.zero_add] at h
  exact join (generated w) h

theorem endStep (w : Word) : Span (last w) 1 (stop (parity w)) 1 := by
  have q := (many w).2.2
  cases h : parity w <;> rw [h] at q <;> simp at q
  · rw [last,show config (zeros w) [true]=config 1 [true] by simp [config,q]]
    refine ⟨rfl,?_,rfl⟩
    intro i g
    rw [show i=0 by omega]
    exact fun m => (by decide : (1:Nat)≠0) (congrArg Fin.val m.1)
  rw [last,show config (zeros w) [true]=config 3 [true] by simp [config,q]]
  refine ⟨rfl,?_,rfl⟩
  intro i g
  rw [show i=0 by omega]
  exact fun m => (by decide : (3:Nat)≠0) (congrArg Fin.val m.1)

theorem history (w : Word) :
    Span (initial (tape w)) (Scan.count prog (tape w)) (stop (parity w)) (writes w+1) := by
  rw [count,←Nat.add_assoc]
  exact join (atLast w) (endStep w)

theorem result (w : Word) : Scan.outcome prog (tape w)=stop (parity w) := (history w).1

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Parity
