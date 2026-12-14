from pathlib import Path
params=[z.split()for z in open('zparams')]
with open('library/Rule30/QuickLibraryMux.lean','w') as f:
 def o(s=''):print(s,file=f)
 o('import Rule30.QuickLibraryLiteral')
 for i in range(10):o(f'import Rule30.QuickLibraryBridge{i}')
 o('''
/-!
All sixteen maps use the same pulse detector and the same time
budget of 103 ticks. The initial selector is the complement of
the first data bit, so the input table is reindexed once.
-/
namespace Rule30.Quick.Seven.Library

def board : Nat → Wire''')
 for b,w,label,g,p,e in params:
  o(f'  | {b} => setup {label.lower()} {w} {"true" if p=="1" else "false"} {e}')
 o('  | _ => empty')
 o('''
private theorem select {a : Wire} {g : Nat} (h : Gate a g) (w : Nat) (q : Bool) (e : Nat)
    (f : Nat) (h1 : ∀ m v, flip e (pick g m (flip w v))=pick f m v) :
    Gate (setup a w q e) f := by
  intro m v
  rw [←h1]
  exact wired h w q e m v

theorem gates (g : Nat) (l : g<16) : Gate (board g) g := by''')
 for b,w,label,g,p,e in params:
  o('  rcases g with _|g')
  o(f'  · exact select {label}.proof {w} {"true" if p=="1" else "false"} {e} {b} (by decide +kernel)')
 o('  omega')
 o('''
def matrix (f : Fin 16) := f.val/4+4*(f.val%4)
def logic (f : Fin 16) (a b : Bool) := pick f.val a b

theorem evaluate (f : Fin 16) (a b : Bool) :
    Sends (board (matrix f)) (slot (!a) b) (target (logic f a b)) := by
  have q : pick (matrix f) (!a) b=logic f a b :=
    (show ∀ f : Fin 16, ∀ a b, pick (matrix f) (!a) b=logic f a b by decide +kernel) f a b
  rw [←q]
  exact gates _ (by unfold matrix;omega) _ _

theorem duration : ∀ f : Fin 16, (board (matrix f)).time=103 := by
  decide +kernel

end Rule30.Quick.Seven.Library''')
