import Rule30.HiddenFollowCountdownSpark

/-!
The pulse delay is produced by a fixed operator and independently
loaded operand pairs. One failed product adds exactly one stationary
beat. The number of operands has no prescribed upper bound.
-/
namespace Rule30.HiddenFollow.Phase.Countdown
open HiddenTile
open Bridge (Arrival)
open Ruler (frame)

abbrev Data := List (Bool × Bool)

def head := List.replicate 9 false ++ [true,false,true,false]
def record18 (a b : Bool) := (List.replicate 18 (record a b)).flatten
def padding := List.replicate 22 false ++ [true,false,true,false,true,false]
def bundle (a b : Bool) := record18 a b ++ padding

def code : Data → List Bool
  | [] => []
  | (a,b)::u => bundle a b ++ code u

def slots (u : Data) := head++code u

def beats : Data → Nat
  | [] => 0
  | (a,b)::u => 157+(!(a && b)).toNat+beats u

def amount (u : Data) := 16+beats u

theorem setup : distance head=11595 ∧ head.length=13 ∧ finish .low head=.base ∧
    1033+elapsed .low head=9792 := by decide +kernel

set_option maxRecDepth 10000 in
theorem one (a b : Bool) : distance (bundle a b)=127755 ∧ (bundle a b).length=136 ∧
    finish .base (bundle a b)=.base ∧
    elapsed .base (bundle a b)=612*(157+(!(a && b)).toNat) := by
  cases a <;> cases b <;> decide +kernel

theorem size (u : Data) : distance (code u)=127755*u.length ∧
    (code u).length=136*u.length ∧ finish .base (code u)=.base ∧
    elapsed .base (code u)=612*beats u ∧ beats u+dot u=158*u.length := by
  induction u with
  | nil => decide +kernel
  | cons z u ih =>
    obtain ⟨a,b⟩ := z
    obtain ⟨w,l,d,t⟩ := one a b
    rw [code,beats,dot,distance_append,List.length_append,finish_append,elapsed_append,
      w,l,d,t,List.length_cons,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2.1]
    have h := ih.2.2.2.2
    cases a && b <;> simp <;> omega

theorem shape (u : Data) : distance (slots u)=11595+127755*u.length ∧
    (5+13*(slots u).length)%34=4 ∧ finish .low (slots u)=.base ∧
    1033+elapsed .low (slots u)=612*amount u ∧
    amount u+dot u=16+158*u.length := by
  obtain ⟨w,l,d,t⟩ := setup
  obtain ⟨g,h,e,k,y⟩ := size u
  rw [slots,distance_append,List.length_append,finish_append,elapsed_append,
    w,l,d,g,h,e,k,amount]
  exact ⟨rfl,by omega,rfl,by omega,by omega⟩

def port (n : Nat) : Int := 11756+127755*↑n

theorem location (u : Data) : port u.length-↑(distance (slots u))=161 := by
  rw [(shape u).1]
  unfold port
  omega

def On (x : Row) (a b : Bool) (u : Data) :=
  Spark.On x (port u.length) a b ∧ Cold x (port u.length) 5 (slots u) ∧
    Tap.Supply x 161 4

variable {x : Row} {a b : Bool} {u : Data}

theorem On.hot (h : On x true true u) : Counter x 161 (amount u) := by
  have z := h.1.hot.go h.2.1
  obtain ⟨_,l,d,t,_⟩ := shape u
  rw [location,d,t] at z
  refine ⟨h.2.2,fun i e => (z.1 i e).rephase (by omega),z.2.1,by change _=4%34;omega⟩

theorem On.off (h : On x a b u) (l : (a && b)=false) : Idle x 161 := by
  refine ⟨h.2.2,fun i => ?_⟩
  have w : Cold x (port u.length) 5 (slots u++[]) := by simpa using h.2.1
  have b := w.wait (t:=i) (fun t _ => h.1.off l t)
  have z := b.bottom (h.1.off l i)
  rw [location] at z
  exact z.rephase (by have := (shape u).2.1;omega)

end Rule30.HiddenFollow.Phase.Countdown
