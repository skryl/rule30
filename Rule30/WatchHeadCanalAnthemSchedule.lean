import Rule30.WatchHeadCanalAnthem

/-! Six assignment bits. The first chooses the input at time zero.
The other five are optional causal tests at three genuine launches
of the positive run. No bit fixes the intervening evolution. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Anthem

structure Choices where
  input : Bool
  head : Bool
  left : Bool
  right : Bool
  kept : Bool
  added : Bool
  deriving DecidableEq

def allHigh : Choices := ⟨true,true,true,true,true,true⟩
def real : Bool → Choices
  | true => allHigh
  | false => ⟨false,false,true,true,true,true⟩

variable (n : Nat) (u : Choices)

def headRow := trial (run (board n u.input) 18) (site n+65) u.head
def pairRow := trial (trial (run (headRow n u) 100)
  (site n+164) u.left) (site n+158) u.right
def lastRow := trial (trial (run (pairRow n u) 136)
  (site n+294) u.kept) (site n+292) u.added

def path (t : Nat) :=
  if t<18 then run (board n u.input) t else
  if t<118 then run (headRow n u) (t-18) else
  if t<254 then run (pairRow n u) (t-118) else
  run (lastRow n u) (t-254)

def readings (y : Nat → Row) : Choices :=
  ⟨y 0 (site n+49),y 18 (site n+65),y 118 (site n+164),y 118 (site n+158),
    y 254 (site n+294),y 254 (site n+292)⟩

private theorem zero (x : Row) : run x 0=x := rfl

theorem assigned : readings n (path n u)=u := by
  have h : board n u.input (site n+49)=u.input := by
    cases e : u.input
    · exact (inputBit n).2.1
    exact (inputBit n).1
  simp only [readings,path,if_pos (by decide : 0<18),
    if_neg (by decide : ¬18<18),if_pos (by decide : 18<118),
    if_neg (by decide : ¬118<18),if_neg (by decide : ¬118<118),if_pos (by decide : 118<254),
    if_neg (by decide : ¬254<18),if_neg (by decide : ¬254<118),if_neg (by decide : ¬254<254),
    Nat.sub_self,zero,h,lastRow,pairRow,headRow,trial,if_pos rfl,if_true,
    if_neg (by omega : site n+164≠site n+158),if_neg (by omega : site n+294≠site n+292)]

set_option maxRecDepth 5000
set_option maxHeartbeats 4100000

theorem natural (a : Bool) (g : readings n (run (board n a))=u) :
    path n u=run (board n a) := by
  subst u
  let s := board n a
  have i : (readings n (run s)).input=a := by
    cases a
    · exact (inputBit n).2.1
    exact (inputBit n).1
  have h : headRow n (readings n (run s))=run s 18 := by
    rw [headRow,i]
    exact identity (run s 18) (site n+65)
  have p : pairRow n (readings n (run s))=run s 118 := by
    rw [pairRow,h,←run_add]
    change trial (trial (run s 118) (site n+164) (run s 118 (site n+164))) (site n+158) (run s 118 (site n+158))=run s 118
    rw [identity,identity]
  have q : lastRow n (readings n (run s))=run s 254 := by
    rw [lastRow,p,←run_add,show 118+136=254 by decide]
    simp only [readings,identity]
  funext t
  change path n (readings n (run s)) t=run s t
  rw [path,i,h,p,q]
  split
  · rfl
  split
  · rw [←run_add,Nat.add_sub_cancel' (by omega : 18≤t)]
  split
  · rw [←run_add,Nat.add_sub_cancel' (by omega : 118≤t)]
  rw [←run_add,Nat.add_sub_cancel' (by omega : 254≤t)]

theorem genuine : path n allHigh=run (board n true) := by
  apply natural
  obtain ⟨a,b,c,d,e⟩ := written n
  rw [readings,run,(inputBit n).1,a,b,c,d,e]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Anthem
