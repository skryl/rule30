import Rule30.MovingReelMarchDriveExterior

/-!
A March pass can grow or shrink its observed window. Here the
active region starts with m source cells and the 13-cell arm.
All possible eastmost neighbors are admitted at every tick.
-/
namespace Rule30.MovingReel.March.Cache
open Drive
open Center (driven)
open Center.Reverse (word)
open ForwardLoom.Braid (view)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback (extend)

def advance (c : Command) (m t x : Nat) :=
  [driven x (c.left.testBit t)%2^(13+m),
   driven (x+2^(13+m)) (c.left.testBit t)%2^(13+m)]

def verify (c : Command) (m n : Nat) (accept : Nat → Bool) (t : Nat) : Nat → List Nat → Bool
  | 0,s => s.all (fun x=>accept (x%2^n))
  | k+1,s =>
    (c.left.testBit t || s.all (fun x=>x.testBit 0 == c.low.testBit t)) &&
    verify c m n accept (t+1) k (s.flatMap (advance c m t)).eraseDups

abbrev Test (c : Command) (m n w : Nat) (accept : Nat → Bool) :=
  verify c m n accept 0 26 [c.arm%8192+8192*w]=true

abbrev Good (c : Command) (m n w v : Nat) := Test c m n w (fun x=>x == v)

def Inside (c : Command) (m n : Nat) (accept : Nat → Bool) (x : Row) (t : Nat) :=
  ∃s,word x (-13) (13+m)∈s ∧ verify c m n accept t (26-t) s=true

variable {p : Program} {z : Row} {c : Command} {t m n w v : Nat} {accept : Nat → Bool}

theorem Inside.next (l : t<26) (h : Inside c m n accept z t) (e : z (-14)=c.left.testBit t) :
    (c.left.testBit t=true ∨ z (-13)=c.low.testBit t) ∧ Inside c m n accept (step z) (t+1) := by
  obtain ⟨s,g,d⟩ := h
  rw [show 26-t=26-(t+1)+1 by omega,verify,Bool.and_eq_true] at d
  refine ⟨?_,_,?_,d.2⟩
  · rcases Bool.or_eq_true_iff.mp d.1 with u|u
    · exact .inl u
    have a := List.all_eq_true.mp u _ g
    rw [beq_iff_eq,Center.word_bit _ _ (by omega),Int.natCast_zero,Int.add_zero] at a
    exact .inr a
  rw [show (-13:Int)= -14+1 by decide,Center.Masks.word_next,e]
  apply dedup _ _ [] (.inl _)
  apply List.mem_flatMap.mpr
  refine ⟨_,g,?_⟩
  rw [show (-14:Int)+1= -13 by decide]
  rcases extend z (-13) (13+m) with a|a <;> simp only [a,advance,List.mem_cons] <;> simp

theorem Inside.finish (l : n≤13+m) (h : Inside c m n accept z 26) :
    accept (word (view z (-13)) 0 n)=true := by
  obtain ⟨s,g,d⟩ := h
  rw [Nat.sub_self,verify] at d
  have a := List.all_eq_true.mp d _ g
  rw [cropped _ _ _ _ l] at a
  rw [Center.words_equal (y:=z) (b:= -13) (fun i _=>by simp [view])]
  exact a

theorem travel (e : p 0=some c) (b : Drive.West z p) (f : word z 0 m=w) (g : Test c m n w accept) :
    Drive.West (view (run z 26) (-13)) (rest p) ∧
      ∀t≤26,Inside c m n accept (run z t) t ∧ (t<26 → run z t (-14)=c.left.testBit t) := by
  apply pass e b (Inside c m n accept) _ (fun l h u=>h.next l u)
  intro a
  refine ⟨[c.arm%8192+8192*w],?_,g⟩
  rw [List.mem_singleton,joined,a,show (-13:Int)+↑(13:Nat)=0 by decide,f]

theorem runTest (e : p 0=some c) (b : Drive.West z p) (f : word z 0 m=w)
    (l : n≤13+m) (g : Test c m n w accept) :
    Drive.West (view (run z 26) (-13)) (rest p) ∧ accept (word (view (run z 26) (-13)) 0 n)=true := by
  have h := travel e b f g
  exact ⟨h.1,(h.2 26 (by decide)).1.finish l⟩

structure At (p : Program) (z : Row) (t m w : Nat) : Prop where
  west : Drive.West (station z t) (skip p t)
  data : word (station z t) 0 m=w

theorem At.start (f : word z 0 m=w) (p : Program) : At p (boot p z) 0 m w := by
  have e : station (boot p z) 0=boot p z := by
    rw [station,Nat.mul_zero,run,show position 0=0 by decide]
    funext j;simp [view]
  constructor
  · rw [e,show skip p 0=p by funext j;simp [skip]]
    exact loaded p z
  rw [e,startData,f]

theorem At.next (a : At p z t m w) (e : p t=some c) (l : n≤13+m) (g : Good c m n w v) :
    At p z (t+1) n v := by
  have h := runTest (show skip p t 0=some c by rw [skip,Nat.add_zero,e]) a.west a.data l g
  constructor
  · rw [nextStation,←chain]
    exact h.1
  rw [nextStation]
  exact eq_of_beq h.2

theorem At.pin (a : At p z t m w) {i : Nat} (l : i<m) :
    run z (26*t) (position t+i)=w.testBit i := by
  rw [←a.data,Center.word_bit _ _ l,station,view,Int.zero_add]

end Rule30.MovingReel.March.Cache
