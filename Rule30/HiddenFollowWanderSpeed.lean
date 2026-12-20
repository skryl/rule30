import Rule30.HiddenFollowWander

/-!
A single common periodic rail. The bit computed at the first tap
controls every later travel time. It is still present at each new
tap, where a one-cell intervention would change all future travel
times and the stored bit. There are no interventions in trajectory.
-/
namespace Rule30.HiddenFollow.Phase.Wander.Speed
open Tally (Placed Section mark)
open Ruler (frame)
open HiddenTile.Relay (put)
open Loop.Refire (East)

def pair : List Cmd := [.bare,.op .invert]
def line : Nat → List Cmd
  | 0 => []
  | n+1 => pair++line n

def rate (d : Bool) := if d then 4613 else 4647
def step (d : Bool) : Int := if d then 1564 else 1530
def Ready (x : Row) (j : Int) (d : Bool) := ∀n, Live x j d (line n)

def wire (p k : Nat) :=
  let t := p+45*(k/6177)
  let i := k%6177
  if i<1194 then (body true t).testBit (1193-i)
  else if i<4983 then (Unary.body .invert (t+13)).testBit (4982-i)
  else (body true (t+32)).testBit (6176-i)

def source (a b c : Bool) :=
  Tally.patch (Bridge.source (fun i => wire 16 (-2932-i).toNat) a b c) (-1737) 3 [.sample]

theorem zone (d : Bool) (n : Nat) :
    time d (line n)=n*rate d ∧ value d (line n)=d ∧ space (line n)=6177*n := by
  induction n with
  | zero => simp [line,time,value,space]
  | succ n ih =>
    obtain ⟨z,_,w,t,_⟩ := algebra d pair (line n)
    have f : space pair=6177 ∧ value d pair=d ∧ time d pair=rate d := by cases d <;> decide
    rw [line,t,w,z,f.1,f.2.1,f.2.2,ih.1,ih.2.1,ih.2.2,Nat.succ_mul]
    exact ⟨Nat.add_comm _ _,rfl,by omega⟩

theorem periodic (p k : Nat) : wire p (k+210018)=wire p k := by
  dsimp only [wire]
  rw [show (k+210018)%6177=k%6177 by omega]
  simp only [body,Unary.body,
    show (p+45*((k+210018)/6177))%34=(p+45*(k/6177))%34 by omega,
    show (p+45*((k+210018)/6177)+13)%34=(p+45*(k/6177)+13)%34 by omega,
    show (p+45*((k+210018)/6177)+32)%34=(p+45*(k/6177)+32)%34 by omega]

theorem scroll (p k : Nat) : wire p (k+6177)=wire (p+45) k := by
  dsimp only [wire]
  rw [show (k+6177)%6177=k%6177 by omega,show p+45*((k+6177)/6177)=p+45+45*(k/6177) by omega]

variable {x : Row} {j : Int} {p : Nat} {d : Bool}

theorem installed (h : ∀i,i<j → x i=wire p (j-1-i).toNat) (n : Nat) :
    Placed x j p (remain (line n)) := by
  induction n generalizing j p with
  | zero => trivial
  | succ n ih =>
    change Placed x j p (.sample::.panel .invert::.sample::remain (line n))
    refine ⟨?_,?_,?_,?_⟩
    · change Unary.Read x j p
      intro i l
      rw [h _ (by omega),show (j-1-(j-1194+↑i)).toNat=1193-i by omega,wire]
      rw [show (1193-i)/6177=0 by omega,show (1193-i)%6177=1193-i by omega,if_pos (by omega),
        show 1193-(1193-i)=i by omega,Nat.mul_zero,Nat.add_zero]
    · change Unary.Panel x (j-1194) (p+13) .invert
      intro i l
      rw [h _ (by omega),show (j-1-(j-1194-3789+↑i)).toNat=4982-i by omega,wire]
      rw [show (4982-i)/6177=0 by omega,show (4982-i)%6177=4982-i by omega,
        if_neg (by omega),if_pos (by omega),show 4982-(4982-i)=i by omega,Nat.mul_zero,Nat.add_zero]
    · change Unary.Read x (j-1194-3789) (p+32)
      intro i l
      rw [h _ (by omega),show (j-1-(j-1194-3789-1194+↑i)).toNat=6176-i by omega,wire]
      rw [show (6176-i)/6177=0 by omega,show (6176-i)%6177=6176-i by omega,if_neg (by omega),
        if_neg (by omega),show 6176-(6176-i)=i by omega,Nat.mul_zero,Nat.add_zero]
    change Placed x (j-1194-3789-1194) (p+45) (remain (line n))
    apply ih
    intro i l
    rw [h _ (by omega),show (j-1-i).toNat=(j-1194-3789-1194-1-i).toNat+6177 by omega,scroll]

theorem west (a b c : Bool) (i : Int) (h : i< -2931) :
    source a b c i=wire 16 (-2932-i).toNat := by
  rw [source,Tally.untouched _ _ _ _ _ (.inl
    (by rw [show Tally.width [.sample]=1194 by rfl];omega)),Bridge.source,if_neg (by omega)]

set_option exponentiation.threshold 1800 in
theorem east (a b c : Bool) (i : Int) (h : 44≤i) : source a b c i=false := by
  rw [source,Tally.untouched _ _ _ _ _ (.inr (by omega)),Bridge.source,if_pos (by omega)]
  have g := Nat.mod_eq_of_lt (Bridge.size a b c)
  rw [←g,Nat.testBit_mod_two_pow,decide_eq_false (by omega),Bool.false_and]

theorem start (a b c : Bool) :
    Ready (run (source a b c) 1909) (-1022) (!((a || b) && c)) := by
  let x := source a b c
  have f : East x (-1737) (Bridge.word a b c) := by
    intro i
    rw [show x=source a b c by rfl,source,Tally.untouched _ _ _ _ _ (.inr (by omega)),
      Bridge.source,if_pos (by omega),show (-1737+↑i+1737:Int).toNat=i by omega]
  intro n
  have m : Placed x (-1737) 3 (code (line n)++[.sample]) := by
    rw [rotate]
    refine ⟨(Tally.installed _ _ _ [.sample]).1,?_⟩
    exact installed (j:=-2931) (p:=16) (west a b c) n
  have z := (enter m (Bridge.launch f)).physical
  have w : ∀ d : Bool, 1409+12*d.toNat+mark (Bridge.enter d)=1909 := by decide
  have v : ∀ d, Tap.value (Bridge.enter d)=(!d) := by decide
  rw [w,v,show (-1737:Int)-1194+↑(1909:Nat)= -1022 by decide] at z
  exact z

theorem Ready.raw (h : Ready x j d) : x (j+519)=d := (h 0).1.raw

theorem Ready.write (h : Ready x j d) (b : Bool) :
    Ready (put x (j+519) b) j b := fun n => (h n).write b

theorem append (n r : Nat) : line (n+r)=line n++line r := by
  induction n with
  | zero => simp [line]
  | succ n ih => rw [Nat.succ_add,line,line,ih,List.append_assoc]

theorem Ready.go (h : Ready x j d) (n : Nat) :
    Ready (run x (n*rate d)) (j-step d*↑n) d := by
  intro r
  have e := h (n+r)
  rw [append] at e
  have g := (e.go (u:=line n) (v:=line r)).physical
  rw [(zone d n).1,(zone d n).2.1,(zone d n).2.2,
    show j-↑(6177*n:Nat)+↑(n*rate d:Nat)=j-step d*↑n by
      cases d <;> simp only [rate,step,Bool.false_eq_true,if_false,if_true] <;> omega] at g
  exact g

theorem trajectory (a b c : Bool) (n : Nat) :
    let d := !((a || b) && c)
    let x := source a b c
    let t := 1909+n*rate d
    let i := -503-step d*↑n
    run x t i=d ∧
    ∀e k,run (put (run x t) i e) (k*rate e) (i-step e*↑k)=e := by
  dsimp only
  rw [run_add]
  have h := (start a b c).go n
  have z := h.raw
  rw [show (-1022:Int)-step (!((a || b) && c))*↑n+519= -503-step (!((a || b) && c))*↑n by omega]
    at z
  refine ⟨z,fun e k => ?_⟩
  have y := ((h.write e).go k).raw
  rw [show (-1022:Int)-step (!((a || b) && c))*↑n+519= -503-step (!((a || b) && c))*↑n by omega,
    show (-1022:Int)-step (!((a || b) && c))*↑n-step e*↑k+519=
      -503-step (!((a || b) && c))*↑n-step e*↑k by omega] at y
  exact y

end Rule30.HiddenFollow.Phase.Wander.Speed
